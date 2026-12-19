/**
 * Small, seeded changes to a core text, for differential fuzzing.
 *
 * The mutator works on the tokens of each declaration block. It edits only
 * token spans, so comments and the `-- expect:` header stay. It never edits
 * the first token of a block (the item's own name).
 *
 * The reader it uses (src/text/lexer.ts) is not trusted, and that is fine
 * here: both kernels read the mutated text with their own readers.
 */

import { blocks, lex, type Span, type Tok } from "../../../src/text/lexer.ts";

/** A small, fast, seeded generator (mulberry32). */
export function rng(seed: number): () => number {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

/** A 32-bit FNV-1a hash of a text, to give each file its own seed. */
export function hash(s: string): number {
  let h = 0x811c9dc5;
  for (let i = 0; i < s.length; i++) {
    h ^= s.charCodeAt(i);
    h = Math.imul(h, 0x01000193) >>> 0;
  }
  return h;
}

export interface Mutant {
  /** The kind of change (one of OPS). */
  readonly op: string;
  /** What changed, for a person: the old text, the new text, and the line. */
  readonly desc: string;
  readonly text: string;
}

type Item = [Tok, Span];

interface Edit {
  readonly start: number;
  readonly end: number;
  readonly insert: string;
}

const OPEN: Record<string, string> = { "(": ")", "[": "]", "{": "}", "⟨": "⟩" };
const CLOSE = new Set(Object.values(OPEN));

/** An atom: a token that can stand alone as an argument. */
const isAtom = (t: Tok): boolean =>
  t.t === "Ident" || t.t === "Marked" || t.t === "Num" || t.t === "⊤" || t.t === "⊥" || t.t === "*" || t.t === "𝕀";

/** The index of the token that closes the group opened at `i`, or -1. */
function closer(toks: readonly Item[], i: number): number {
  const open = toks[i]![0].t;
  const close = OPEN[open];
  if (close === undefined) return -1;
  let depth = 0;
  for (let k = i; k < toks.length; k++) {
    const t = toks[k]![0].t;
    if (t === open) depth++;
    else if (t === close) {
      depth--;
      if (depth === 0) return k;
    }
  }
  return -1;
}

/**
 * The "units" of a block: each atom, and each balanced group from its opening
 * to its closing token, as token index ranges [from, to] (inclusive).
 */
function units(toks: readonly Item[]): [number, number][] {
  const out: [number, number][] = [];
  const bound = binders(toks);
  for (let i = 1; i < toks.length; i++) {
    const t = toks[i]![0];
    if (bound.has(i)) continue;
    if (isAtom(t)) {
      // A projection right after the atom belongs to it (`z.p`).
      let j = i;
      while (toks[j + 1] !== undefined && toks[j + 1]![0].t === "Proj") j++;
      out.push([i, j]);
    } else if (OPEN[t.t] !== undefined) {
      const k = closer(toks, i);
      if (k > i) out.push([i, k]);
    }
  }
  return out;
}

/**
 * Segments of a bracketed group at depth one: the parts between `|` or `;`.
 * Each is [from, to] in token indices, with the separator before it (or after
 * it, for the first one) so that removing it leaves a well-formed list.
 */
function segments(toks: readonly Item[], open: number, close: number): [number, number][] {
  const seps: number[] = [];
  let depth = 0;
  for (let k = open + 1; k < close; k++) {
    const t = toks[k]![0].t;
    if (OPEN[t] !== undefined) depth++;
    else if (CLOSE.has(t)) depth--;
    else if (depth === 0 && (t === "|" || t === ";")) seps.push(k);
  }
  if (seps.length === 0) return [];
  const bounds = [open, ...seps, close];
  const out: [number, number][] = [];
  for (let s = 0; s + 1 < bounds.length; s++) out.push([bounds[s]! + 1, bounds[s + 1]! - 1]);
  return out;
}

export const OPS = [
  "rename", // a name becomes another name of the same text (another variable: an index change)
  "mark", // x becomes x@1, or x@k becomes x@(k±1): the same spelling, another binder
  "num", // a number (a level, an endpoint) goes up or down by one
  "dim", // a name becomes the endpoint 0 or 1
  "cof", // ∧ ↔ ∨, ⊤ ↔ ⊥
  "drop", // an argument (an atom or a group) is removed
  "swap", // two neighbouring arguments change places
  "dup", // an argument is written twice
  "dropSeg", // one face of a system, one field of a record, one part of a list is removed
  "swapSeg", // two faces or fields change places
  "graft", // an atom or a group becomes another atom or group of the same text
] as const;
export type Op = (typeof OPS)[number];

interface Ctx {
  readonly src: string;
  readonly toks: readonly Item[];
  readonly all: readonly Item[];
  readonly allUnits: readonly string[];
  /** The names the earlier blocks declare (items and constructors). */
  readonly declared: readonly string[];
  readonly scopes: ReturnType<typeof scopes>;
  /** Token indices that must not change: the declaration's head (`data X`, `axiom a`, the name). */
  readonly head: number;
  readonly r: () => number;
}

/**
 * The token indices of a block that bind a name: the names between `λ` and
 * `.`, the names of a `(x y : A)` telescope, the name of a `⟨i⟩`, and a
 * name right before `.` (`z. A`), and the block's first token.
 */
export function binders(toks: readonly Item[]): Set<number> {
  const out = new Set<number>([0]);
  for (let k = 0; k < toks.length; k++) {
    const t = toks[k]![0].t;
    if (t === "λ") {
      for (let j = k + 1; j < toks.length && toks[j]![0].t !== "."; j++) if (toks[j]![0].t === "Ident") out.add(j);
    } else if (t === "(" || t === "{") {
      let j = k + 1;
      while (j < toks.length && toks[j]![0].t === "Ident") j++;
      if (j > k + 1 && toks[j]?.[0].t === ":") for (let m = k + 1; m < j; m++) out.add(m);
    } else if (t === "⟨" && toks[k + 1]?.[0].t === "Ident" && toks[k + 2]?.[0].t === "⟩") out.add(k + 1);
    else if (t === "Ident" && toks[k + 1]?.[0].t === "." ) out.add(k);
  }
  return out;
}

/** The index of the token that closes the innermost group around `k` (or the block's end). */
function enclosingEnd(toks: readonly Item[], k: number): number {
  let depth = 0;
  for (let j = k - 1; j >= 0; j--) {
    const t = toks[j]![0].t;
    if (CLOSE.has(t)) depth++;
    else if (OPEN[t] !== undefined) {
      if (depth === 0) {
        const e = closer(toks, j);
        return e < 0 ? toks.length : e;
      }
      depth--;
    }
  }
  return toks.length;
}

/** Whether the group opened at `k` is a telescope `(x y : A)`. */
function isTelescope(toks: readonly Item[], k: number): boolean {
  if (toks[k]?.[0].t !== "(" && toks[k]?.[0].t !== "{") return false;
  let j = k + 1;
  while (toks[j]?.[0].t === "Ident") j++;
  return j > k + 1 && toks[j]?.[0].t === ":";
}

/**
 * Each binder of a block with the token range where its name is in view: a
 * λ's, a `⟨i⟩`'s and a `z.`'s names to the end of the group around them; a
 * telescope's names from the end of the telescope to the end of the group
 * around the telescope. (An approximation of the reader's scope.)
 */
export function scopes(toks: readonly Item[]): { at: number; name: string; from: number; to: number }[] {
  const out: { at: number; name: string; from: number; to: number }[] = [];
  const nameOf = (k: number): string => (toks[k]![0] as { name: string }).name;
  for (let k = 1; k < toks.length; k++) {
    const t = toks[k]![0].t;
    if (t === "λ") {
      let j = k + 1;
      const end = enclosingEnd(toks, k);
      for (; j < toks.length && toks[j]![0].t !== "."; j++) if (toks[j]![0].t === "Ident") out.push({ at: j, name: nameOf(j), from: j + 1, to: end });
    } else if (isTelescope(toks, k)) {
      const close = closer(toks, k);
      const end = enclosingEnd(toks, k);
      for (let j = k + 1; toks[j]?.[0].t === "Ident"; j++) out.push({ at: j, name: nameOf(j), from: close + 1, to: end });
    } else if (t === "⟨" && toks[k + 1]?.[0].t === "Ident" && toks[k + 2]?.[0].t === "⟩") {
      out.push({ at: k + 1, name: nameOf(k + 1), from: k + 3, to: enclosingEnd(toks, k) });
    } else if (t === "Ident" && toks[k + 1]?.[0].t === ".") {
      out.push({ at: k, name: nameOf(k), from: k + 2, to: enclosingEnd(toks, k) });
    }
  }
  return out;
}

/** The names in view at token `k`, innermost first (with repeats, for marks). */
const inView = (c: Ctx, k: number): string[] =>
  c.scopes.filter((b) => b.from <= k && k < b.to).sort((a, b) => b.at - a.at).map((b) => b.name);

const pick = <T>(r: () => number, xs: readonly T[]): T | undefined => (xs.length === 0 ? undefined : xs[Math.floor(r() * xs.length)]);
const textOf = (c: Ctx, [a, b]: [number, number]): string => c.src.slice(c.toks[a]![1].start, c.toks[b]![1].end);
const spanOf = (c: Ctx, [a, b]: [number, number]): Span => ({ start: c.toks[a]![1].start, end: c.toks[b]![1].end });

function propose(op: Op, c: Ctx): Edit[] | null {
  const { toks, r } = c;
  const idx = (pred: (t: Tok, k: number) => boolean): number[] => toks.map((_, k) => k).filter((k) => k > c.head && pred(toks[k]![0], k));
  const identsOf = ([a, b]: [number, number]): string[] => {
    const inner = new Set(c.scopes.filter((x) => x.at >= a && x.at <= b).map((x) => x.name));
    return toks.slice(a, b + 1).filter(([t]) => t.t === "Ident").map(([t]) => (t as { name: string }).name).filter((n) => !inner.has(n));
  };
  const fits = (u: [number, number], k: number): boolean => {
    const ok = new Set([...inView(c, k), ...c.declared]);
    return identsOf(u).every((n) => ok.has(n));
  };
  const bound = binders(toks);
  const use = (t: Tok, k: number): boolean => t.t === "Ident" && !bound.has(k);
  switch (op) {
    case "rename": {
      // Mostly a use (another variable in view: an index change); sometimes a binder (which uses it binds).
      const k = pick(r, r() < 0.85 ? idx(use) : idx((t, j) => t.t === "Ident" && bound.has(j)));
      if (k === undefined) return null;
      const old = c.src.slice(toks[k]![1].start, toks[k]![1].end);
      const pool = r() < 0.85 ? [...inView(c, k), ...c.declared] : c.all.filter(([t]) => t.t === "Ident").map(([, s]) => c.src.slice(s.start, s.end));
      const names = [...new Set(pool)].filter((n) => n !== old);
      const n = pick(r, names);
      return n === undefined ? null : [{ ...toks[k]![1], insert: n }];
    }
    case "mark": {
      const shadowed = idx((t, j) => (t.t === "Ident" && !bound.has(j) && inView(c, j).filter((n) => n === t.name).length >= 2) || t.t === "Marked");
      const k = pick(r, shadowed);
      if (k === undefined) return null;
      const t = toks[k]![0];
      const sp = toks[k]![1];
      if (t.t === "Ident") return [{ ...sp, insert: `${c.src.slice(sp.start, sp.end)}@1` }];
      if (t.t !== "Marked") return null;
      const base = c.src.slice(sp.start, sp.end).replace(/@[0-9]+$/, "");
      const past = r() < 0.5 ? t.past + 1 : t.past - 1;
      return [{ ...sp, insert: past <= 0 ? base : `${base}@${past}` }];
    }
    case "num": {
      const k = pick(r, idx((t) => t.t === "Num"));
      if (k === undefined) return null;
      const t = toks[k]![0];
      if (t.t !== "Num") return null;
      // A level stands after `Type`, `⊔` or `+`, or inside `{…}`; any other number is an endpoint.
      const prev = toks[k - 1]?.[0].t;
      let depthBrace = 0;
      for (let j = 0; j < k; j++) depthBrace += toks[j]![0].t === "{" ? 1 : toks[j]![0].t === "}" ? -1 : 0;
      const level = prev === "Type" || prev === "⊔" || prev === "+" || (depthBrace > 0 && toks.slice(0, k).reverse().find(([x]) => x.t === "{" || x.t === "=" || x.t === ":" || x.t === ";")?.[0].t === "{");
      const n = !level ? 1 - Math.min(1, t.n) : t.n === 0 ? 1 : r() < 0.5 ? t.n - 1 : t.n + 1;
      return [{ ...toks[k]![1], insert: String(n) }];
    }
    case "dim": {
      // Prefer names next to `=`, which are dimensions in a face.
      const near = idx((t, j) => use(t, j) && (toks[j - 1]?.[0].t === "=" || toks[j + 1]?.[0].t === "="));
      const k = pick(r, near.length > 0 && r() < 0.7 ? near : idx(use));
      if (k === undefined) return null;
      return [{ ...toks[k]![1], insert: r() < 0.5 ? "0" : "1" }];
    }
    case "cof": {
      const k = pick(r, idx((t) => t.t === "∧" || t.t === "∨" || t.t === "⊤" || t.t === "⊥"));
      if (k === undefined) return null;
      const swap: Record<string, string> = { "∧": "∨", "∨": "∧", "⊤": "⊥", "⊥": "⊤" };
      return [{ ...toks[k]![1], insert: swap[toks[k]![0].t]! }];
    }
    case "drop": {
      // An argument: a unit right after an atom, a closing token or another unit.
      const us = units(toks).filter(([a]) => {
        const prev = toks[a - 1]?.[0];
        return a > c.head && !isTelescope(toks, a) && prev !== undefined && (isAtom(prev) || CLOSE.has(prev.t) || prev.t === "Proj");
      });
      const u = pick(r, us);
      if (u === undefined) return null;
      const sp = spanOf(c, u);
      return [{ start: toks[u[0] - 1]![1].end, end: sp.end, insert: "" }];
    }
    case "swap": {
      const us = units(toks).filter(([a]) => a > c.head && !isTelescope(toks, a) && toks[a]![0].t !== "{");
      const pairs: [[number, number], [number, number]][] = [];
      for (let i = 0; i + 1 < us.length; i++) {
        const a = us[i]!;
        const b = us.find((x) => x[0] === a[1] + 1);
        if (b !== undefined) pairs.push([a, b]);
      }
      const p = pick(r, pairs);
      if (p === undefined) return null;
      const [a, b] = p;
      const sa = spanOf(c, a);
      const sb = spanOf(c, b);
      return [{ start: sa.start, end: sb.end, insert: `${textOf(c, b)}${c.src.slice(sa.end, sb.start)}${textOf(c, a)}` }];
    }
    case "dup": {
      const us = units(toks).filter(([a]) => {
        const prev = toks[a - 1]?.[0];
        return a > c.head && !isTelescope(toks, a) && prev !== undefined && (isAtom(prev) || CLOSE.has(prev.t));
      });
      const u = pick(r, us);
      if (u === undefined) return null;
      const sp = spanOf(c, u);
      return [{ start: sp.end, end: sp.end, insert: ` ${textOf(c, u)}` }];
    }
    case "dropSeg":
    case "swapSeg": {
      const groups = idx((t) => t.t === "[" || t.t === "{").map((k) => [k, closer(toks, k)] as const).filter(([, e]) => e > 0);
      const withSegs = groups.map(([a, b]) => segments(toks, a, b)).filter((s) => s.length >= 2);
      const segs = pick(r, withSegs);
      if (segs === undefined) return null;
      const s = Math.floor(r() * segs.length);
      const seg = segs[s]!;
      if (op === "dropSeg") {
        // Remove the segment with the separator before it (or after it, for the first).
        if (s === 0) return [{ start: toks[seg[0]]![1].start, end: toks[segs[1]![0]]![1].start, insert: "" }];
        return [{ start: toks[segs[s - 1]![1]]![1].end, end: toks[seg[1]]![1].end, insert: "" }];
      }
      const t = (s + 1) % segs.length;
      const [x, y] = s < t ? [seg, segs[t]!] : [segs[t]!, seg];
      if (x[0] > x[1] || y[0] > y[1]) return null;
      const sx = spanOf(c, x);
      const sy = spanOf(c, y);
      return [{ start: sx.start, end: sy.end, insert: `${textOf(c, y)}${c.src.slice(sx.end, sy.start)}${textOf(c, x)}` }];
    }
    case "graft": {
      const u = pick(r, units(toks).filter(([a]) => a > c.head && !isTelescope(toks, a) && toks[a]![0].t !== "{"));
      if (u === undefined) return null;
      const old = textOf(c, u);
      // Mostly a unit of the same block whose names are all in view here; sometimes any unit of the text.
      const local = units(toks).filter((w) => w[0] > c.head && !isTelescope(toks, w[0]) && fits(w, u[0]) && textOf(c, w) !== old && textOf(c, w).length < 200);
      const n = r() < 0.85 && local.length > 0 ? textOf(c, pick(r, local)!) : pick(r, c.allUnits.filter((x) => x !== old && x.length < 200));
      return n === undefined ? null : [{ ...spanOf(c, u), insert: n }];
    }
  }
}

/** How often each operation is tried, relative to the others. */
const WEIGHT: Record<Op, number> = { rename: 5, mark: 1, num: 3, dim: 3, cof: 2, drop: 1, swap: 1, dup: 1, dropSeg: 3, swapSeg: 2, graft: 5 };

function weighted(r: () => number, ops: readonly Op[]): Op {
  const total = ops.reduce((a, o) => a + WEIGHT[o], 0);
  let x = r() * total;
  for (const o of ops) {
    x -= WEIGHT[o];
    if (x < 0) return o;
  }
  return ops[ops.length - 1]!;
}

function apply(src: string, edits: readonly Edit[]): string {
  let out = src;
  for (const e of [...edits].sort((a, b) => b.start - a.start)) out = out.slice(0, e.start) + e.insert + out.slice(e.end);
  return out;
}

const lineOf = (src: string, off: number): number => src.slice(0, off).split("\n").length;

/**
 * Up to `count` different mutants of `src`, from the seed. Each mutant makes
 * one change. Returns fewer when the text has few places to change.
 */
export function mutants(src: string, seed: number, count: number, ops: readonly Op[] = OPS): Mutant[] {
  const r = rng(seed);
  let blockToks: Item[][];
  try {
    blockToks = blocks(src).map((b) => lex(src, b.start, b.end));
  } catch {
    return [];
  }
  blockToks = blockToks.filter((t) => t.length > 1);
  if (blockToks.length === 0) return [];
  const all = blockToks.flat();
  const scopesOf = blockToks.map((t) => scopes(t));
  // The names each block declares: its first token, and in a data block each constructor (a name that starts a line, before `:`).
  const declares = blockToks.map((toks) => {
    const out = [src.slice(toks[0]![1].start, toks[0]![1].end)];
    for (let k = 1; k + 1 < toks.length; k++) {
      const sp = toks[k]![1];
      if (toks[k]![0].t === "Ident" && toks[k + 1]![0].t === ":" && /\n[ ]*$/.test(src.slice(Math.max(0, sp.start - 40), sp.start))) out.push(src.slice(sp.start, sp.end));
    }
    return out;
  });
  const allUnits = [...new Set(blockToks.flatMap((toks) => units(toks).map(([a, b]) => src.slice(toks[a]![1].start, toks[b]![1].end))))];
  const out: Mutant[] = [];
  const seen = new Set<string>([src]);
  // Later blocks hold the definition under test more often than the first ones; weight by size.
  const weights = blockToks.map((t) => t.length);
  const total = weights.reduce((a, b) => a + b, 0);
  for (let tries = 0; out.length < count && tries < count * 20; tries++) {
    let x = r() * total;
    let bi = 0;
    while (bi < weights.length - 1 && x >= weights[bi]!) x -= weights[bi++]!;
    const toks = blockToks[bi]!;
    const op = weighted(r, ops);
    const declared = [...declares.slice(0, bi).flat(), ...(declares[bi] ?? []).slice(1)];
    const first = toks[0]![0];
    const head = first.t === "Reserved" || first.t === "axiom" || first.t === "sealed" || first.t === "symbol" ? 1 : 0;
    const edits = propose(op, { src, toks, all, allUnits, declared, scopes: scopesOf[bi]!, head, r });
    if (edits === null || edits.length === 0) continue;
    const text = apply(src, edits);
    if (seen.has(text)) continue;
    seen.add(text);
    const e = edits[0]!;
    const old = src.slice(e.start, e.end).replace(/\s+/g, " ");
    const ins = e.insert.replace(/\s+/g, " ");
    out.push({ op, desc: `line ${lineOf(src, e.start)}: \`${old.slice(0, 80)}\` → \`${ins.slice(0, 80)}\``, text });
  }
  return out;
}
