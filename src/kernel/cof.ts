/**
 * Branches: the cofibration that a judgment stands under (cubical.md,
 * "Entailment and the shape of the context").
 *
 * The context's cofibration is always ONE CONSISTENT CONJUNCTION: a
 * union-find over dimension variables (each sent to the representative of its
 * class: an endpoint if the class has one, else its least variable), the
 * cofibration variables that are true, and the proposition symbols that are
 * true (sealed.md). Under such a conjunction a cofibration holds exactly when
 * it is true at the conjunction's generic point, so `holds` simply evaluates
 * it there. A judgment under a hypothesis φ runs once for each clause of φ's
 * disjunctive normal form (relative to the branch) that can hold: `clauses`.
 */

import { internal, LimitError } from "./error.ts";
import type { Val } from "./value.ts";

/** A dimension as the union-find knows it: "0", "1" or "v<level>". */
export type DimKey = string;

/** What the branch needs from the table: the symbols that a symbol entails, itself included; and the step meter. */
export interface SymbolTable {
  symbolEntails(name: string): ReadonlySet<string>;
  /** One step of work, counted against the step limit. */
  tick(): void;
}

export class Branch {
  /** Each dimension variable (by level) that is identified with another dimension, and its representative. */
  readonly reps: ReadonlyMap<number, DimKey>;
  /** The cofibration variables (by level) that are true. */
  readonly cofs: ReadonlySet<number>;
  /** The proposition symbols that are true, closed under their bounds. */
  readonly syms: ReadonlySet<string>;

  constructor(reps: ReadonlyMap<number, DimKey>, cofs: ReadonlySet<number>, syms: ReadonlySet<string>) {
    this.reps = reps;
    this.cofs = cofs;
    this.syms = syms;
  }

  static readonly EMPTY = new Branch(new Map(), new Set(), new Set());

  /** The representative of a dimension. */
  find(k: DimKey): DimKey {
    if (!k.startsWith("v")) return k;
    return this.reps.get(Number(k.slice(1))) ?? k;
  }

  /** The branch with r = s added, or `null` if that makes it inconsistent (0 = 1). */
  equate(r: DimKey, s: DimKey): Branch | null {
    const a = this.find(r);
    const b = this.find(s);
    if (a === b) return this;
    if (!a.startsWith("v") && !b.startsWith("v")) return null;
    // the representative: an endpoint, else the least variable
    const aFirst = !a.startsWith("v") || (b.startsWith("v") && Number(a.slice(1)) < Number(b.slice(1)));
    const [to, from] = aFirst ? [a, b] : [b, a];
    const reps = new Map<number, DimKey>();
    for (const [x, rep] of this.reps) reps.set(x, rep === from ? to : rep);
    reps.set(Number(from.slice(1)), to);
    return new Branch(reps, this.cofs, this.syms);
  }

  withCof(level: number): Branch {
    return new Branch(this.reps, new Set([...this.cofs, level]), this.syms);
  }

  withSymbol(entailed: ReadonlySet<string>): Branch {
    return new Branch(this.reps, this.cofs, new Set([...this.syms, ...entailed]));
  }

  /** The same string for two branches exactly when they are the same conjunction. */
  key(): string {
    const reps = [...this.reps].sort((x, y) => x[0] - y[0]).map(([x, rep]) => `${x}=${rep}`);
    const cofs = [...this.cofs].sort((x, y) => x - y);
    const syms = [...this.syms].sort();
    return `${reps.join(",")}|${cofs.join(",")}|${JSON.stringify(syms)}`;
  }
}

function force(v: Val): Val {
  let w = v;
  while (w.tag === "Thunk") w = w.lazy.get();
  return w;
}

/** The key of a dimension value. */
export function dimKey(v: Val): DimKey {
  const w = force(v);
  if (w.tag === "I0") return "0";
  if (w.tag === "I1") return "1";
  if (w.tag === "Neu" && w.head.tag === "Var" && w.spine.length === 0) return `v${w.head.level}`;
  return internal(`a ${w.tag} where a dimension was expected`);
}

/** Whether the cofibration holds in the branch: its truth at the branch's generic point. */
export function holds(b: Branch, phi: Val): boolean {
  const c = force(phi);
  switch (c.tag) {
    case "CofTop":
      return true;
    case "CofBot":
      return false;
    case "CofEq":
      return b.find(dimKey(c.left)) === b.find(dimKey(c.right));
    case "CofAnd":
      return holds(b, c.left) && holds(b, c.right);
    case "CofOr":
      return holds(b, c.left) || holds(b, c.right);
    case "CofSym":
      return b.syms.has(c.name);
    case "Neu":
      if (c.head.tag === "Var" && c.spine.length === 0) return b.cofs.has(c.head.level);
      return internal("a neutral cofibration that is no variable");
    default:
      return internal(`a ${c.tag} where a cofibration was expected`);
  }
}

/** One clause of a hypothesis: the branch with it assumed, and the atoms that it added, in order. */
export interface Clause {
  readonly branch: Branch;
  readonly atoms: readonly Val[];
}

/**
 * The clauses of φ relative to the branch: φ's disjunctive normal form, each
 * disjunct assumed in the branch, the inconsistent ones and those that
 * entail another dropped. If the branch entails φ there is one clause and it
 * adds nothing. If none can hold the list is empty: a judgment under φ then
 * holds with nothing checked (a dead position, cubical.md).
 */
export function clauses(t: SymbolTable, b: Branch, phi: Val): Clause[] {
  if (holds(b, phi)) return [{ branch: b, atoms: [] }];
  const out: Clause[] = [];
  split(t, b, [phi], [], [], out);
  // Two clauses that entail each other have one branch (its representatives are canonical): keep the first.
  const seen = new Set<string>();
  const distinct = out.filter((c) => {
    t.tick();
    const key = c.branch.key();
    if (seen.has(key)) return false;
    seen.add(key);
    return true;
  });
  // Dropping a clause that entails another saves work and changes no answer: what holds in a
  // branch holds in every stronger one. The test is quadratic, so long lists keep theirs, as AnTT's do.
  if (distinct.length > SUBSUME_MOST) return distinct;
  return distinct.filter((c, k) =>
    !distinct.some((d, j) => {
      t.tick();
      return j !== k && d.atoms.every((a) => holds(c.branch, a));
    }),
  );
}

/** The longest list of clauses that `clauses` searches for one that entails another. */
const SUBSUME_MOST = 64;

/** The most clauses of one hypothesis, as in AnTT (cof.rs `split`: `Limit::Rows`); the step limit alone lets them fill memory. */
const CLAUSES_MOST = 2 ** 20;

/** The disjuncts of a disjunction, left to right. */
function disjuncts(phi: Val): Val[] {
  const c = force(phi);
  return c.tag === "CofOr" ? [...disjuncts(c.left), ...disjuncts(c.right)] : [c];
}

function split(t: SymbolTable, b: Branch, work: Val[], choices: Val[], atoms: Val[], out: Clause[]): void {
  if (out.length > CLAUSES_MOST) throw new LimitError(`a hypothesis has more than ${CLAUSES_MOST} clauses`);
  let cur = b;
  const todo = [...work];
  const choose = [...choices];
  const added = [...atoms];
  while (todo.length > 0) {
    t.tick();
    const c = force(todo.shift() as Val);
    switch (c.tag) {
      case "CofTop":
        break;
      case "CofBot":
        return;
      case "CofEq": {
        const next = cur.equate(dimKey(c.left), dimKey(c.right));
        if (next === null) return;
        if (next !== cur) added.push(c);
        cur = next;
        break;
      }
      case "CofAnd":
        todo.unshift(c.left, c.right);
        break;
      case "CofOr":
        choose.push(c);
        break;
      case "CofSym":
        if (!cur.syms.has(c.name)) {
          cur = cur.withSymbol(t.symbolEntails(c.name));
          added.push(c);
        }
        break;
      case "Neu":
        if (c.head.tag !== "Var" || c.spine.length !== 0) return internal("a neutral cofibration that is no variable");
        if (!cur.cofs.has(c.head.level)) {
          cur = cur.withCof(c.head.level);
          added.push(c);
        }
        break;
      default:
        return internal(`a ${c.tag} where a cofibration was expected`);
    }
  }
  while (choose.length > 0) {
    t.tick();
    const c = choose.shift() as Val;
    if (holds(cur, c)) continue;
    for (const d of disjuncts(c)) split(t, cur, [d], choose, added, out);
    return;
  }
  t.tick();
  out.push({ branch: cur, atoms: added });
}

/** Whether φ entails ψ in the branch: ψ holds in every clause of φ. */
export function entails(t: SymbolTable, b: Branch, phi: Val, psi: Val): boolean {
  return clauses(t, b, phi).every((c) => holds(c.branch, psi));
}

/** Equality of cofibrations: bi-entailment. */
export function cofEquiv(t: SymbolTable, b: Branch, phi: Val, psi: Val): boolean {
  return entails(t, b, phi, psi) && entails(t, b, psi, phi);
}
