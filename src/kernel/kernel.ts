/**
 * The kernel's front doors (interface.md): a definition, an axiom, a record
 * declaration, a data declaration. Each door walks the raw terms, type-checks
 * them, and only then installs the item. A refused item leaves the table as
 * it was.
 */

import { at, fail, KernelError, LimitError, type ErrorKind } from "./error.ts";
import { levelFitsIn, levelParam, type Level } from "./level.ts";
import {
  agreement,
  bind,
  check,
  checkAgainstTele,
  checkCof,
  checkTele,
  emptyCtx,
  evalIn,
  sortOf,
  typeLevel,
  under,
  type Ctx,
} from "./check.ts";
import { checkBoundary } from "./boundary.ts";
import { Branch } from "./cof.ts";
import { conv } from "./conv.ts";
import { conFieldType, conIndices } from "./data.ts";
import { dataType } from "./eval.ts";
import { Globals, type ConDecl, type DataItem, type FieldDecl, type SortDecl, type Tele } from "./globals.ts";
import { INTERVAL } from "./value.ts";
import { installPrelude } from "./prelude.ts";
import { walk, walkLevel } from "./walk.ts";
import type { Term } from "./term.ts";

export interface DefinitionDecl {
  readonly name: string;
  readonly levelParams: readonly string[];
  readonly type: Term;
  readonly body: Term;
}

export interface AxiomDecl {
  readonly name: string;
  readonly levelParams: readonly string[];
  readonly type: Term;
}

/** `sealed f : A [ψ ↦ u]` (sealed.md). */
export interface SealedDecl {
  readonly name: string;
  readonly levelParams: readonly string[];
  readonly type: Term;
}

/** `symbol p ≤ ψ` (sealed.md). A symbol has no level parameters. */
export interface SymbolDecl {
  readonly name: string;
  readonly bound: Term;
}

export interface RecordDecl {
  readonly name: string;
  readonly levelParams: readonly string[];
  readonly universe: Level;
  readonly params: Tele;
  readonly fields: Tele;
}

export interface DataDecl {
  readonly levelParams: readonly string[];
  readonly universe: Level;
  readonly params: Tele;
  readonly sorts: readonly SortDecl[];
  readonly cons: readonly ConDecl[];
}

export type { ConDecl, FieldDecl, SortDecl, Tele };

/** What a door says. A limit is neither yes nor no: the item was not admitted, and not refused either. */
export type Verdict =
  | { readonly ok: true }
  | { readonly ok: false; readonly kind: ErrorKind; readonly message: string }
  | { readonly ok: false; readonly kind: "ResourceLimit"; readonly message: string };

export interface KernelOptions {
  /** The most evaluation and conversion steps one door may take. */
  readonly stepLimit?: number;
}

export class Kernel {
  readonly globals: Globals;

  constructor(options: KernelOptions = {}) {
    this.globals = new Globals(options.stepLimit ?? 50_000_000);
    installPrelude(this.globals);
  }

  addDefinition(d: DefinitionDecl): Verdict {
    return this.door(() => {
      const g = this.globals;
      this.fresh(d.name);
      const n = d.levelParams.length;
      walk(g, d.type, 0, n, "K");
      walk(g, d.body, 0, n, "t");
      sortOf(g, emptyCtx, d.type);
      check(g, emptyCtx, d.body, evalIn(g, emptyCtx, d.type));
      g.add({ kind: "def", name: d.name, levelParams: d.levelParams, type: d.type, body: d.body, sealed: false, order: g.nextOrder() });
    });
  }

  /** Δ5: the name is admitted by its type alone, and never unfolds. */
  addAxiom(d: AxiomDecl): Verdict {
    return this.door(() => {
      const g = this.globals;
      this.fresh(d.name);
      walk(g, d.type, 0, d.levelParams.length, "K");
      sortOf(g, emptyCtx, d.type);
      g.add({ kind: "def", name: d.name, levelParams: d.levelParams, type: d.type, body: null, sealed: false, order: g.nextOrder() });
    });
  }

  /** sealed.md, "The sealed constant": a type that is a subtype as written, under a face of symbols. */
  addSealed(d: SealedDecl): Verdict {
    return this.door(() => {
      const g = this.globals;
      this.fresh(d.name);
      walk(g, d.type, 0, d.levelParams.length, "K");
      if (d.type.tag !== "SubTy") return fail("InvalidSeal", `the type of the sealed ${d.name} is not a subtype A [ψ ↦ u]`);
      if (!isSymbolFace(d.type.cof)) {
        fail("InvalidSeal", `the face of the sealed ${d.name} is not written with symbols, ⊤ and ∧ alone`);
      }
      sortOf(g, emptyCtx, d.type);
      g.add({ kind: "def", name: d.name, levelParams: d.levelParams, type: d.type, body: null, sealed: true, order: g.nextOrder() });
    });
  }

  /** sealed.md, "The proposition symbol": `symbol p ≤ ψ`, ψ written with symbols, ⊤ and ∧ alone. */
  addSymbol(s: SymbolDecl): Verdict {
    return this.door(() => {
      const g = this.globals;
      this.fresh(s.name);
      walk(g, s.bound, 0, 0, "φ");
      if (!isSymbolFace(s.bound)) fail("InvalidSeal", `the bound of ${s.name} is not written with symbols, ⊤ and ∧ alone`);
      const entails = new Set([s.name]);
      const collect = (t: Term): void => {
        if (t.tag === "CofSym") for (const q of g.symbolEntails(t.name)) entails.add(q);
        if (t.tag === "CofAnd") {
          collect(t.left);
          collect(t.right);
        }
      };
      collect(s.bound);
      g.add({ kind: "symbol", name: s.name, bound: s.bound, entails, order: g.nextOrder() });
    });
  }

  /** signatures.md, "Record declarations": nominal, non-recursive, one universe. */
  addRecord(r: RecordDecl): Verdict {
    return this.door(() => {
      const g = this.globals;
      this.fresh(r.name);
      const names = [...r.params, ...r.fields].map((e) => e.name);
      if (new Set(names).size !== names.length) {
        fail("InvalidSignature", "two parameters or fields of the record share a name");
      }
      const n = r.levelParams.length;
      walkLevel(r.universe, n);
      r.params.forEach((p, k) => walk(g, p.type, k, n));
      r.fields.forEach((f, k) => walk(g, f.type, r.params.length + k, n));
      const ps = checkTele(g, emptyCtx, r.params, null, "the parameter");
      checkTele(g, ps, r.fields, r.universe, "the field");
      g.add({ kind: "record", ...r, order: g.nextOrder() });
    });
  }

  /** signatures.md, "What the kernel accepts". */
  addData(d: DataDecl): Verdict {
    return this.door(() => {
      const g = this.globals;
      const first = d.sorts[0];
      if (first === undefined) return fail("InvalidSignature", "a data declaration has at least one sort");
      const own = new Set<string>();
      for (const s of d.sorts) {
        if (own.has(s.name)) fail("DuplicateDefinition", `two sorts are named ${s.name}`);
        this.fresh(s.name);
        own.add(s.name);
      }
      for (const c of d.cons) {
        if (own.has(c.name)) fail("DuplicateDefinition", `${c.name} is declared twice in this declaration`);
        if (g.takenByItem(c.name)) fail("DuplicateDefinition", `${c.name} is already declared`);
        own.add(c.name);
      }
      this.walkData(d);
      const np = d.params.length;
      const ps = checkTele(g, emptyCtx, d.params, null, "the parameter");
      const params = ps.env;
      for (const s of d.sorts) checkTele(g, ps, s.indices, d.universe, "the index");
      for (const con of d.cons) {
        let exts: Ctx = ps;
        for (const field of con.fields) {
          if (field.tag === "ext") {
            const level = typeLevel(g, exts, field.type);
            if (!levelFitsIn(level, d.universe)) {
              fail("InvalidSignature", `the type of the field ${field.name} of ${con.name} does not fit in the declared universe`);
            }
            [exts] = bind(exts, evalIn(g, exts, field.type));
          } else {
            const doms = checkTele(g, exts, field.doms, d.universe, "the domain");
            checkAgainstTele(g, doms, field.indices, at(d.sorts, field.sort).indices, params.slice(0, np));
          }
        }
        checkAgainstTele(g, exts, con.indices, at(d.sorts, con.sort).indices, params.slice(0, np));
      }
      d.cons.forEach((_, ci) => checkBoundary(d, ci));
      // the faces are typed with the declaration in view: install it, and take it out if they fail
      const item: DataItem = { kind: "data", name: first.name, ...d, order: g.nextOrder() };
      g.add(item);
      try {
        for (const con of d.cons) this.checkFaces(item, con);
      } catch (e) {
        g.remove(item);
        throw e;
      }
    });
  }

  /**
   * A path constructor's faces (signatures.md R4; theory-data.md S8, S9):
   * each is walked, and checked at X p̄ ē under its equation, in the context
   * of the parameters, ALL the fields and the dimensions; any two agree
   * where both equations hold.
   */
  private checkFaces(data: DataItem, con: ConDecl): void {
    if (con.faces.length === 0) return;
    const g = this.globals;
    const np = data.params.length;
    const nd = con.dims.length;
    const depth = np + con.fields.length + nd;
    for (const f of con.faces) {
      walk(g, f.cof, depth, data.levelParams.length, "φ", nd);
      walk(g, f.body, depth, data.levelParams.length, "t", nd);
    }
    const levels = data.levelParams.map((_, k) => levelParam(k));
    let c = checkTele(g, emptyCtx, data.params, null, "the parameter");
    const params = c.env;
    const values = [];
    for (let k = 0; k < con.fields.length; k++) {
      let x;
      [c, x] = bind(c, conFieldType(g, data, levels, con, params, values, k));
      values.push(x);
    }
    for (let k = 0; k < nd; k++) [c] = bind(c, INTERVAL);
    const sortName = at(data.sorts, con.sort).name;
    const target = dataType(sortName, levels, [...params, ...conIndices(g, levels, con, params, values)]);
    const cofs = con.faces.map((f) => {
      checkCof(g, c, f.cof);
      return evalIn(g, c, f.cof);
    });
    con.faces.forEach((f, k) => under(g, at(cofs, k), () => check(g, c, f.body, target)));
    agreement(g, c, con.faces, cofs, (a, b) => conv(g, c.depth, target, a, b), `two faces of the constructor ${con.name}`);
  }

  private walkData(d: DataDecl): void {
    const g = this.globals;
    const n = d.levelParams.length;
    const np = d.params.length;
    walkLevel(d.universe, n);
    d.params.forEach((p, k) => walk(g, p.type, k, n));
    for (const s of d.sorts) s.indices.forEach((i, k) => walk(g, i.type, np + k, n));
    for (const con of d.cons) {
      const target = d.sorts[con.sort];
      if (target === undefined) return fail("InvalidSignature", `the constructor ${con.name} builds no sort of the declaration`);
      let exts = 0;
      for (const field of con.fields) {
        if (field.tag === "ext") {
          walk(g, field.type, np + exts, n);
          exts += 1;
          continue;
        }
        const sort = d.sorts[field.sort];
        if (sort === undefined) return fail("InvalidSignature", `the field ${field.name} names no sort of the declaration`);
        field.doms.forEach((dom, k) => walk(g, dom.type, np + exts + k, n));
        if (field.indices.length !== sort.indices.length) {
          fail("InvalidSignature", `the field ${field.name} gives ${sort.name} ${field.indices.length} indices, not ${sort.indices.length}`);
        }
        for (const t of field.indices) walk(g, t, np + exts + field.doms.length, n);
      }
      if (con.indices.length !== target.indices.length) {
        fail("InvalidSignature", `the constructor ${con.name} gives ${target.name} ${con.indices.length} indices, not ${target.indices.length}`);
      }
      for (const t of con.indices) walk(g, t, np + exts, n);
    }
  }

  private fresh(name: string): void {
    if (this.globals.taken(name)) fail("DuplicateDefinition", `${name} is already declared`);
  }

  /** Runs a door's checks: a refusal or a limit becomes the verdict, and nothing was installed. */
  private door(body: () => void): Verdict {
    this.globals.steps = 0;
    this.globals.branch = Branch.EMPTY;
    try {
      body();
      return { ok: true };
    } catch (e) {
      if (e instanceof KernelError) return { ok: false, kind: e.kind, message: e.message };
      if (e instanceof LimitError) return { ok: false, kind: "ResourceLimit", message: e.message === "steps" ? "the step limit was reached" : e.message };
      if (e instanceof RangeError) return { ok: false, kind: "ResourceLimit", message: "the term is nested too deeply" };
      throw e;
    }
  }
}

/** The shape rule's grammar (sealed.md): `ψ ::= Υ p | ⊤ | ψ ∧ ψ`. */
function isSymbolFace(t: Term): boolean {
  if (t.tag === "CofSym" || t.tag === "CofTop") return true;
  return t.tag === "CofAnd" && isSymbolFace(t.left) && isSymbolFace(t.right);
}
