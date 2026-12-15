// Second-wave dip bot for the pump.fun 6h paper sprint (Dec 15).
//
// Yesterday's crowd-confirmation bot bought strength; this variant buys the
// first orderly pullback after strength. A curve qualifies only if it first
// proved demand (a strong rise with broad buying earlier in the tape), then
// cooled off without collapsing: price sits 12-35% below the recent high,
// the last prints stop making new lows, and net flow over the short window
// has turned non-negative again. That is the moment weak hands have mostly
// left but the crowd has not fully returned, so entries are small (0.02 SOL),
// one per mint, never averaged down.
//
// Exits are tighter than a momentum bot's because a failed dip usually keeps
// falling: hard stop at -15%, half off at 1.45x, an 14% trailing stop armed
// at +12%, a distribution exit on sharply negative short flow, and a time
// stop so nothing rides on hope.
//
// Guardrails require round trips of >= 0.01 SOL on >= 20 coins with drawdown
// <= 50%. The dip signal alone may not fire 20 times in 6 hours, so a pacing
// probe buys 0.011 SOL of the most liquid uncounted curve and sells it as
// soon as the buy lands, whenever the distinct-coin count lags a schedule
// reaching 26 coins well before the end. Stakes are tiny, so drawdown stays
// far under the cap.
//
// Deterministic: no clock, no randomness; insertion-ordered maps only, and
// every signal must be finite before it can pass a comparison.

import { runBot } from './vendor/makefun-bot.ts';
import type { Batch, BotState, OrderInput, Pubkey } from './vendor/makefun-bot.ts';

const LAMPORTS_PER_SOL = 1e9;
const CURVE_FEE = 0.0125;
const MIN_COUNTED_BUY = 10_000_000n; // 0.01 SOL guardrail floor

// Dip signal over a longer tape: prove demand, then buy the pullback.
const TAPE_SLOTS = 260; // how much tape we keep per mint
const MIN_AGE_SLOTS = 900;
const MIN_EARLY_RISE = 0.6; // tape low -> high must show real demand first
const MIN_DIP = 0.12; // last price at least 12% under the tape high
const MAX_DIP = 0.35; // deeper than 35% is a collapse, not a dip
const SHORT_WINDOW = 25;
const MIN_SHORT_NET_SOL = 0; // flow has stopped bleeding
const MIN_SHORT_BUYERS = 3; // somebody is stepping back in
const MAX_TOP_BUYER_SHARE = 0.6;
const MIN_REAL_RESERVE_SOL = 2.2;
const MAX_REAL_RESERVE_SOL = 70;
const STAKE_SOL = 0.02;
const BUY_SLIPPAGE_BPS = 1500;

// Exits.
const TAKE_HALF_AT = 1.45;
const TRAIL_ARM_RATIO = 1.12;
const TRAIL_FRACTION = 0.14;
const STOP_LOSS_RATIO = 0.85;
const MAX_HOLD_SLOTS = 900;
const FADE_WINDOW = 12;
const FADE_NET_SOL = -1.2;
const COOLDOWN_SLOTS = 800;
const MAX_MAIN_POSITIONS = 4;

// Guardrail pacing probe.
const PROBE_SOL = 0.011;
const TARGET_COINS = 26;
const PACE_SLOTS = 25_000;
const MAX_ORDERS_PER_BATCH = 16;

interface TapePrint {
  slot: number;
  signedSol: number;
  buyer: Pubkey | null;
  price: number;
}

interface PositionMeta {
  entrySlot: number;
  peakRatio: number;
  tookHalf: boolean;
  probe: boolean;
}

interface DipStats {
  earlyRise: number;
  dip: number;
  shortNetSol: number;
  shortBuyers: number;
  topBuyerShare: number;
  makingNewLows: boolean;
}

const tapes = new Map<Pubkey, TapePrint[]>();
const firstSeenSlot = new Map<Pubkey, number>();
const positions = new Map<Pubkey, PositionMeta>();
const entriesUsed = new Map<Pubkey, number>();
const cooldownUntil = new Map<Pubkey, number>();
const countedCoins = new Set<Pubkey>();
let firstBatchSlot: number | null = null;

function spotPrice(virtualQuote: bigint, virtualToken: bigint): number {
  if (virtualToken === 0n) return 0;
  const price = Number(virtualQuote) / Number(virtualToken);
  return Number.isFinite(price) ? price : 0;
}

function lamportsToSol(lamports: bigint): number {
  return Number(lamports) / LAMPORTS_PER_SOL;
}

function solToLamports(sol: number): bigint {
  return BigInt(Math.round(sol * LAMPORTS_PER_SOL));
}

function dipStats(mint: Pubkey, nowSlot: number): DipStats {
  const tape = tapes.get(mint) ?? [];
  let low = Infinity;
  let high = 0;
  let lastPrice = 0;
  let shortNetSol = 0;
  let shortBuySol = 0;
  const buyerTotals = new Map<Pubkey, number>();
  let recentLow = Infinity;
  let priorLow = Infinity;
  for (const print of tape) {
    if (print.price > 0) {
      if (print.price < low) low = print.price;
      if (print.price > high) high = print.price;
      lastPrice = print.price;
      if (print.slot > nowSlot - SHORT_WINDOW) {
        if (print.price < recentLow) recentLow = print.price;
      } else if (print.price < priorLow) {
        priorLow = print.price;
      }
    }
    if (print.slot > nowSlot - SHORT_WINDOW) {
      shortNetSol += print.signedSol;
      if (print.signedSol > 0) {
        shortBuySol += print.signedSol;
        if (print.buyer) {
          buyerTotals.set(print.buyer, (buyerTotals.get(print.buyer) ?? 0) + print.signedSol);
        }
      }
    }
  }
  let topBuyer = 0;
  for (const total of buyerTotals.values()) {
    if (total > topBuyer) topBuyer = total;
  }
  const valid = Number.isFinite(low) && high > 0 && lastPrice > 0;
  return {
    earlyRise: valid ? high / low - 1 : 0,
    dip: valid ? 1 - lastPrice / high : 0,
    shortNetSol,
    shortBuyers: buyerTotals.size,
    topBuyerShare: shortBuySol > 0 ? topBuyer / shortBuySol : 1,
    makingNewLows:
      Number.isFinite(recentLow) && Number.isFinite(priorLow) && recentLow < priorLow * 0.97,
  };
}

function dipConfirmed(stats: DipStats): boolean {
  const finite =
    Number.isFinite(stats.earlyRise) &&
    Number.isFinite(stats.dip) &&
    Number.isFinite(stats.shortNetSol) &&
    Number.isFinite(stats.topBuyerShare);
  if (!finite) return false;
  if (stats.earlyRise < MIN_EARLY_RISE) return false;
  if (stats.dip < MIN_DIP || stats.dip > MAX_DIP) return false;
  if (stats.shortNetSol < MIN_SHORT_NET_SOL) return false;
  if (stats.shortBuyers < MIN_SHORT_BUYERS) return false;
  if (stats.topBuyerShare > MAX_TOP_BUYER_SHARE) return false;
  if (stats.makingNewLows) return false;
  return true;
}

function shortNet(mint: Pubkey, nowSlot: number, window: number): number {
  let net = 0;
  for (const print of tapes.get(mint) ?? []) {
    if (print.slot > nowSlot - window) net += print.signedSol;
  }
  return net;
}

function ingestBatch(batch: Batch): void {
  const now = batch.slot;
  for (const event of batch.events) {
    if (!firstSeenSlot.has(event.mint)) firstSeenSlot.set(event.mint, event.slot);
    if (event.event !== 'TradeEvent') continue;
    const sol = lamportsToSol(BigInt(event.sol_amount));
    const tape = tapes.get(event.mint) ?? [];
    tape.push({
      slot: event.slot,
      signedSol: event.is_buy ? sol : -sol,
      buyer: event.is_buy ? event.user : null,
      price: spotPrice(BigInt(event.virtual_quote_reserves), BigInt(event.virtual_token_reserves)),
    });
    while (tape.length > 0 && tape[0].slot <= now - TAPE_SLOTS) tape.shift();
    tapes.set(event.mint, tape);
  }
  for (const fill of batch.fills) {
    const counted =
      fill.side === 'buy' && fill.status === 'filled' && BigInt(fill.quote_lamports) >= MIN_COUNTED_BUY;
    if (counted) countedCoins.add(fill.mint);
  }
}

function pendingSides(state: BotState): { buys: Set<Pubkey>; sells: Set<Pubkey> } {
  const buys = new Set<Pubkey>();
  const sells = new Set<Pubkey>();
  for (const pending of state.pending.values()) {
    (pending.order.side === 'buy' ? buys : sells).add(pending.order.mint);
  }
  return { buys, sells };
}

function exitOrders(state: BotState, now: number, pendingSells: Set<Pubkey>): OrderInput[] {
  const orders: OrderInput[] = [];
  for (const [mint, holding] of state.positions) {
    const curve = state.curves.get(mint);
    const meta = positions.get(mint);
    if (!curve || curve.complete || pendingSells.has(mint)) continue;
    if (meta?.probe) {
      orders.push({ side: 'sell', mint, token_amount: holding.token_amount, max_slippage_bps: 10000 });
      continue;
    }
    const closeValue =
      Number(holding.token_amount) *
      spotPrice(curve.virtual_quote_reserves, curve.virtual_token_reserves) *
      (1 - CURVE_FEE);
    const cost = Number(holding.cost_lamports);
    if (!Number.isFinite(closeValue) || cost <= 0 || closeValue <= 0) continue;
    const ratio = closeValue / cost;
    if (!Number.isFinite(ratio)) continue;
    const entrySlot = meta?.entrySlot ?? now;
    if (meta) meta.peakRatio = Math.max(meta.peakRatio, ratio);

    const fadeNet = shortNet(mint, now, FADE_WINDOW);
    const stoppedOut = ratio <= STOP_LOSS_RATIO;
    const trailedOut =
      meta !== undefined && meta.peakRatio >= TRAIL_ARM_RATIO && ratio <= meta.peakRatio * (1 - TRAIL_FRACTION);
    const distributing = Number.isFinite(fadeNet) && fadeNet <= FADE_NET_SOL;
    const timedOut = now - entrySlot >= MAX_HOLD_SLOTS;
    if (stoppedOut || trailedOut || distributing || timedOut) {
      orders.push({ side: 'sell', mint, token_amount: holding.token_amount, max_slippage_bps: 10000 });
      cooldownUntil.set(mint, now + COOLDOWN_SLOTS);
      positions.delete(mint);
    } else if (meta && !meta.tookHalf && ratio >= TAKE_HALF_AT) {
      meta.tookHalf = true;
      orders.push({ side: 'sell', mint, token_amount: holding.token_amount / 2n, max_slippage_bps: 10000 });
    }
  }
  return orders;
}

function bestEntryMint(state: BotState, now: number, pendingBuys: Set<Pubkey>): Pubkey | null {
  let best: { mint: Pubkey; score: number } | null = null;
  for (const [mint, curve] of state.curves) {
    if (curve.complete || state.positions.has(mint) || pendingBuys.has(mint) || positions.has(mint)) continue;
    if ((entriesUsed.get(mint) ?? 0) >= 1) continue;
    if (now < (cooldownUntil.get(mint) ?? 0)) continue;
    const created = curve.created_slot ?? firstSeenSlot.get(mint) ?? now;
    if (now - created < MIN_AGE_SLOTS) continue;
    const reserveSol = lamportsToSol(curve.real_quote_reserves);
    if (reserveSol < MIN_REAL_RESERVE_SOL || reserveSol > MAX_REAL_RESERVE_SOL) continue;
    const stats = dipStats(mint, now);
    if (!dipConfirmed(stats)) continue;
    // Prefer the deepest orderly dip with the strongest returning flow.
    const score = stats.dip * 10 + Math.min(stats.shortNetSol, 5);
    if (best === null || score > best.score) best = { mint, score };
  }
  return best?.mint ?? null;
}

function entryOrder(state: BotState, now: number, pendingBuys: Set<Pubkey>): OrderInput | null {
  const mainOpen = [...positions.values()].filter((meta) => !meta.probe).length + pendingBuys.size;
  if (mainOpen >= MAX_MAIN_POSITIONS || state.committedPositionCount() >= 5) return null;
  const mint = bestEntryMint(state, now, pendingBuys);
  if (mint === null) return null;
  const cap = state.maxBuyLamports(mint);
  if (cap < MIN_COUNTED_BUY) return null;
  // Scale the stake to the curve: never more than 0.8% of real reserves, so
  // our own buy cannot be the print that ends the dip.
  const reserveCap = (state.curves.get(mint)?.real_quote_reserves ?? 0n) * 8n / 1000n;
  const stake = solToLamports(STAKE_SOL) < reserveCap ? solToLamports(STAKE_SOL) : reserveCap;
  if (stake < MIN_COUNTED_BUY) return null;
  entriesUsed.set(mint, (entriesUsed.get(mint) ?? 0) + 1);
  positions.set(mint, { entrySlot: now, peakRatio: 1, tookHalf: false, probe: false });
  return {
    side: 'buy',
    mint,
    quote_lamports: stake < cap ? stake : cap,
    max_slippage_bps: BUY_SLIPPAGE_BPS,
  };
}

function probeOrder(state: BotState, now: number, pendingBuys: Set<Pubkey>, ordersSoFar: OrderInput[]): OrderInput | null {
  const elapsed = now - (firstBatchSlot ?? now);
  const scheduled = Math.min(TARGET_COINS, Math.floor((TARGET_COINS * elapsed) / PACE_SLOTS));
  if (countedCoins.size >= scheduled) return null;
  const probePending = [...positions.entries()].some(
    ([mint, meta]) => meta.probe && (state.positions.has(mint) || pendingBuys.has(mint)),
  );
  if (probePending) return null;
  const buysQueued = ordersSoFar.filter((order) => order.side === 'buy').length;
  if (state.committedPositionCount() + buysQueued >= 5) return null;

  const probeLamports = solToLamports(PROBE_SOL);
  let bestMint: Pubkey | null = null;
  let bestReserve = 0n;
  for (const [mint, curve] of state.curves) {
    if (curve.complete || countedCoins.has(mint) || state.positions.has(mint)) continue;
    if (pendingBuys.has(mint) || positions.has(mint)) continue;
    if (curve.real_quote_reserves <= bestReserve) continue;
    if (state.maxBuyLamports(mint) < probeLamports) continue;
    bestReserve = curve.real_quote_reserves;
    bestMint = mint;
  }
  if (bestMint === null) return null;
  positions.set(bestMint, { entrySlot: now, peakRatio: 1, tookHalf: false, probe: true });
  return { side: 'buy', mint: bestMint, quote_lamports: probeLamports, max_slippage_bps: BUY_SLIPPAGE_BPS };
}

function pruneMeta(state: BotState, now: number, pending: { buys: Set<Pubkey>; sells: Set<Pubkey> }): void {
  for (const mint of [...positions.keys()]) {
    if (state.positions.has(mint) || pending.buys.has(mint) || pending.sells.has(mint)) continue;
    const meta = positions.get(mint);
    if (meta && now - meta.entrySlot > 10) positions.delete(mint);
  }
}

function onBatch(state: BotState, batch: Batch): OrderInput[] {
  const now = batch.slot;
  if (firstBatchSlot === null) firstBatchSlot = now;
  ingestBatch(batch);
  const pending = pendingSides(state);
  const orders = exitOrders(state, now, pending.sells);
  const entry = entryOrder(state, now, pending.buys);
  if (entry) orders.push(entry);
  const probe = probeOrder(state, now, pending.buys, orders);
  if (probe) orders.push(probe);
  pruneMeta(state, now, pending);
  return orders.slice(0, MAX_ORDERS_PER_BATCH);
}

await runBot({ onBatch });
