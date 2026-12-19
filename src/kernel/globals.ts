/**
 * The table of admitted items: definitions, axioms, data declarations and
 * declared records. A door adds an item only after every check on it passed.
 */

import { Branch, type SymbolTable } from "./cof.ts";
import { GiveUp, LimitError } from "./error.ts";
import type { Level } from "./level.ts";
import type { Face, Term, TypedName } from "./term.ts";

export type Tele = readonly TypedName[];

export interface DefItem {
  readonly kind: "def";
  readonly name: string;
  readonly levelParams: readonly string[];
  readonly type: Term;
  /** `null` for an axiom and for a sealed constant. */
  readonly body: Term | null;
  /**
   * A sealed constant (sealed.md): its type is a subtype `A [ψ ↦ u]`, and
   * a reference to it is read as `out_s` of the constant, of type `A`.
   */
  readonly sealed: boolean;
  /** The place of the item in the table; later items unfold first. */
  readonly order: number;
}

export interface RecordItem {
  readonly kind: "record";
  readonly name: string;
  readonly levelParams: readonly string[];
  readonly universe: Level;
  /** Each parameter stands under the earlier ones. */
  readonly params: Tele;
  /** Each field stands under all parameters and the earlier fields. */
  readonly fields: Tele;
  readonly order: number;
}

/** A field of a constructor (signatures.md, "What the kernel accepts"). */
export type FieldDecl =
  /** An external field: its type stands under the parameters and the earlier EXTERNAL fields. */
  | { readonly tag: "ext"; readonly name: string; readonly type: Term }
  /**
   * A recursive field `(ȳ : doms) → X ē`. Its domains and indices stand under
   * the parameters, the earlier external fields and the earlier domains.
   */
  | {
      readonly tag: "rec";
      readonly name: string;
      readonly doms: Tele;
      readonly sort: number;
      readonly indices: readonly Term[];
    };

export interface ConDecl {
  readonly name: string;
  /** The sort it builds, by position in the declaration. */
  readonly sort: number;
  readonly fields: readonly FieldDecl[];
  /** The target's index terms, under the parameters and the external fields. */
  readonly indices: readonly Term[];
  /**
   * The dimensions of a path constructor (hits.md); none for a point
   * constructor. They come after all the fields.
   */
  readonly dims: readonly string[];
  /**
   * The boundary `[ξ ↦ m | …]`: each face is one equation between the
   * dimensions and 0 or 1, and its term stands under the parameters, ALL the
   * fields and the dimensions.
   */
  readonly faces: readonly Face[];
}

export interface SortDecl {
  readonly name: string;
  /** Under all parameters and the earlier indices. */
  readonly indices: Tele;
}

export interface DataItem {
  readonly kind: "data";
  /** The first sort's name. */
  readonly name: string;
  readonly levelParams: readonly string[];
  readonly universe: Level;
  readonly params: Tele;
  readonly sorts: readonly SortDecl[];
  readonly cons: readonly ConDecl[];
  readonly order: number;
}

/** A proposition symbol `symbol p ≤ ψ` (sealed.md). */
export interface SymbolItem {
  readonly kind: "symbol";
  readonly name: string;
  /** ψ: written with symbols, ⊤ and ∧ alone. */
  readonly bound: Term;
  /** The symbols that `Υ p` entails: p, and those its bound entails. */
  readonly entails: ReadonlySet<string>;
  readonly order: number;
}

export type Item = DefItem | RecordItem | DataItem | SymbolItem;

export interface SortRef {
  readonly data: DataItem;
  readonly sort: number;
}

export interface ConRef {
  readonly data: DataItem;
  readonly index: number;
  readonly decl: ConDecl;
}

/**
 * The names of the kernel's own definitions (the universe built-ins and the
 * Kan rules' helpers). No text may declare them, even before they exist here.
 */
export const KERNEL_NAMES: ReadonlySet<string> = new Set([
  "Prim.Fiber",
  "Prim.IsContr",
  "Prim.Equiv",
  "hcom:V",
  "coe:V/along",
  "coe:V/across",
  "hcom:composite",
]);

const GIVE_UP = new GiveUp("an attempt of conversion spent its steps");

export class Globals implements SymbolTable {
  private readonly items = new Map<string, Item>();
  private readonly sortTable = new Map<string, SortRef>();
  /** Constructors by name; constructors of different declarations may share one. */
  private readonly conNames = new Map<string, ConRef[]>();
  private count = 0;
  /** Work done in the current door, and the most it may do. */
  steps = 0;
  stepLimit: number;
  /** The cofibration that the judgment under way stands under. */
  branch: Branch = Branch.EMPTY;
  /** The step after which the attempt under way gives up (conv.ts `unfold`); none if Infinity. */
  attemptUntil = Infinity;
  /** The last level given to a fresh dimension (negative: no context has it). */
  private lastFresh = 0;

  constructor(stepLimit: number) {
    this.stepLimit = stepLimit;
  }

  tick(): void {
    this.steps += 1;
    if (this.steps > this.stepLimit) throw new LimitError("steps");
    if (this.steps > this.attemptUntil) throw GIVE_UP;
  }

  /**
   * A level for a dimension variable that no context and no branch has. The
   * Kan operations look at a line at such a dimension to see its shape;
   * nothing they return holds it.
   */
  freshDimLevel(): number {
    this.lastFresh -= 1;
    return this.lastFresh;
  }

  nextOrder(): number {
    return this.count;
  }

  /** Whether the name is taken by anything: a definition, a record, a sort or a constructor. */
  taken(name: string): boolean {
    return this.takenByItem(name) || this.conNames.has(name);
  }

  /** Whether the name is taken by a definition, a record or a sort. A constructor may share only another constructor's name. */
  takenByItem(name: string): boolean {
    return this.items.has(name) || this.sortTable.has(name) || KERNEL_NAMES.has(name);
  }

  /** Every installed constructor named `name`, in the order of their declarations. */
  consNamed(name: string): readonly ConRef[] {
    return this.conNames.get(name) ?? [];
  }

  def(name: string): DefItem | undefined {
    const item = this.items.get(name);
    return item?.kind === "def" ? item : undefined;
  }

  symbol(name: string): SymbolItem | undefined {
    const item = this.items.get(name);
    return item?.kind === "symbol" ? item : undefined;
  }

  symbolEntails(name: string): ReadonlySet<string> {
    return this.symbol(name)?.entails ?? new Set([name]);
  }

  /** Runs `f` with the branch `b` current. */
  withBranch<T>(b: Branch, f: () => T): T {
    const saved = this.branch;
    this.branch = b;
    try {
      return f();
    } finally {
      this.branch = saved;
    }
  }

  record(name: string): RecordItem | undefined {
    const item = this.items.get(name);
    return item?.kind === "record" ? item : undefined;
  }

  sort(name: string): SortRef | undefined {
    return this.sortTable.get(name);
  }

  con(sort: string, con: string): ConRef | undefined {
    const ref = this.sortTable.get(sort);
    if (ref === undefined) return undefined;
    const index = ref.data.cons.findIndex((c) => c.name === con && c.sort === ref.sort);
    const decl = ref.data.cons[index];
    return decl === undefined ? undefined : { data: ref.data, index, decl };
  }

  /** Takes out the last item added, a data declaration (a door that installed it to check its faces, and then refused it). */
  remove(item: DataItem): void {
    this.count -= 1;
    for (const s of item.sorts) this.sortTable.delete(s.name);
    for (const decl of item.cons) {
      const list = this.conNames.get(decl.name) ?? [];
      list.pop();
      if (list.length === 0) this.conNames.delete(decl.name);
    }
  }

  add(item: Item): void {
    this.count += 1;
    if (item.kind === "data") {
      item.sorts.forEach((s, sort) => this.sortTable.set(s.name, { data: item, sort }));
      item.cons.forEach((decl, index) => {
        const list = this.conNames.get(decl.name) ?? [];
        list.push({ data: item, index, decl });
        this.conNames.set(decl.name, list);
      });
      return;
    }
    this.items.set(item.name, item);
  }
}
