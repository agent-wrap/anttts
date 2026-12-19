/**
 * Universe levels (core.md "Universes"; theory.md T5).
 *
 * A level is kept in max-plus normal form, max(base, α₁ + n₁, …), with one
 * entry per level parameter, sorted by parameter. It is also SATURATED: the
 * base is at least every offset (α + 1 is stored as max(1, α + 1)). With both
 * properties, two levels are equal exactly when their normal forms are equal
 * (rule T3), so the kernel never needs a solver for levels.
 */

import { fail } from "./error.ts";

export interface LevelTerm {
  /** The position of a level parameter among the enclosing item's level parameters. */
  readonly param: number;
  readonly offset: number;
}

export interface Level {
  readonly base: number;
  readonly terms: readonly LevelTerm[];
}

/** The largest number that a level written in a term may hold (`Level::INPUT_MAX`). */
export const LEVEL_INPUT_MAX = 2 ** 24;

export function levelConst(n: number): Level {
  return { base: n, terms: [] };
}

export function levelParam(param: number, offset = 0): Level {
  return { base: offset, terms: [{ param, offset }] };
}

/**
 * The bound on every level the kernel computes (AnTT's `Level::LIMIT` is
 * 2⁶²). Below 2⁵² the sum of two levels is still an exact JavaScript number.
 */
export const LEVEL_LIMIT = 2 ** 52;

/** ℓ + k (T5.1). */
export function levelSucc(l: Level, k = 1): Level {
  // saturated: the base bounds every offset
  if (l.base + k > LEVEL_LIMIT) fail("LevelTooLarge", `a level above ${LEVEL_LIMIT} arises`);
  return {
    base: l.base + k,
    terms: l.terms.map((t) => ({ param: t.param, offset: t.offset + k })),
  };
}

/** ℓ ⊔ ℓ′ (T5.2). The result is saturated if both arguments are. */
export function levelMax(a: Level, b: Level): Level {
  const offsets = new Map<number, number>();
  for (const t of [...a.terms, ...b.terms]) {
    offsets.set(t.param, Math.max(offsets.get(t.param) ?? 0, t.offset));
  }
  const terms = [...offsets]
    .sort(([p], [q]) => p - q)
    .map(([param, offset]) => ({ param, offset }));
  return { base: Math.max(a.base, b.base), terms };
}

/** Builds the normal form of max(base, α₁ + n₁, …) from any list of entries. */
export function levelOf(base: number, terms: readonly LevelTerm[]): Level {
  return terms.reduce(
    (acc, t) => levelMax(acc, levelParam(t.param, t.offset)),
    levelConst(base),
  );
}

/** Equality of levels is equality of normal forms (T3). */
export function levelEq(a: Level, b: Level): boolean {
  return (
    a.base === b.base &&
    a.terms.length === b.terms.length &&
    a.terms.every((t, k) => {
      const u = b.terms[k];
      return u !== undefined && u.param === t.param && u.offset === t.offset;
    })
  );
}

/** ℓ fits in the universe at u when ℓ ⊔ u = u (T5.4; signatures.md R6). */
export function levelFitsIn(l: Level, u: Level): boolean {
  return levelEq(levelMax(l, u), u);
}

/**
 * Instantiates the level parameters by `args` (T5.5). `null` stands for the
 * identity: inside a declaration its level parameters stand for themselves.
 */
export function levelInst(l: Level, args: readonly Level[] | null): Level {
  if (args === null) return l;
  let result = levelConst(l.base);
  for (const t of l.terms) {
    const arg = args[t.param];
    if (arg === undefined) throw new Error(`level parameter ${t.param} has no argument`);
    result = levelMax(result, levelSucc(arg, t.offset));
  }
  return result;
}


export function showLevel(l: Level, names: readonly string[] = []): string {
  const parts: string[] = [];
  const largest = l.terms.reduce((m, t) => Math.max(m, t.offset), 0);
  if (l.terms.length === 0 || l.base > largest) parts.push(String(l.base));
  for (const t of l.terms) {
    const name = names[t.param] ?? `ℓ${t.param}`;
    parts.push(t.offset === 0 ? name : `${name} + ${t.offset}`);
  }
  return parts.join(" ⊔ ");
}
