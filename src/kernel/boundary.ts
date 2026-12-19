/**
 * The boundary of a path constructor, checked by its shape alone, before
 * the declaration exists (signatures.md R4 and BdryTm; hits.md "This stage";
 * theory-data.md 17.3). The faces are typed later, with the declaration in
 * view (kernel.ts).
 *
 * A face is ONE equation between the constructor's dimensions and 0 or 1:
 * `i = ε`, or a diagonal `i = j` of two different dimensions. Its term is a
 * boundary term:
 *
 *   m ::= x ē            a recursive field at external terms
 *       | c′ ē m̄         an earlier point constructor
 *       | c′{ℓ̄} p̄ ē m̄ r̄   an earlier path constructor, at the own levels and parameters
 *       | λa. m          at a recursive field that still takes arguments
 *       | hcom r s (X p̄ ē) [ψ ↦ y. m | …] m    a composite at a sort of this declaration (B5)
 *       | fcoe r s (z. X p̄ ē) m                a fibre coercion at a sort with indices (B6)
 *
 * An external term mentions no recursive field and nothing of this
 * declaration: neither its sorts, nor its constructors, nor its eliminators.
 */

import { fail } from "./error.ts";
import { levelEq, levelParam } from "./level.ts";
import type { ConDecl, FieldDecl } from "./globals.ts";
import type { DataDecl } from "./kernel.ts";
import { spine, subterms, type Term } from "./term.ts";

function bad(con: ConDecl, why: string): never {
  return fail("InvalidSignature", `constructor ${con.name}: ${why}`);
}

/** One side of a face's equation: an end, or a dimension by its position. */
type Atom = { readonly end: 0 | 1 } | { readonly dim: number };

/** The face that `phi` states, as a key that two orientations share; "constant" for one that always or never holds; `null` for no equation of atoms. */
function faceKey(phi: Term, nd: number): string | "constant" | null {
  const atom = (t: Term): Atom | null => {
    if (t.tag === "I0") return { end: 0 };
    if (t.tag === "I1") return { end: 1 };
    if (t.tag === "Var" && t.index < nd) return { dim: nd - 1 - t.index };
    return null;
  };
  if (phi.tag !== "CofEq") return null;
  const a = atom(phi.left);
  const b = atom(phi.right);
  if (a === null || b === null) return null;
  if ("dim" in a && "dim" in b) {
    if (a.dim === b.dim) return "constant";
    return `d${Math.min(a.dim, b.dim)}=d${Math.max(a.dim, b.dim)}`;
  }
  // a dimension is "d<k>" and an end a bare digit, so `x = 1` is not the diagonal of dimensions 0 and 1
  if ("dim" in a && "end" in b) return `d${a.dim}=${b.end}`;
  if ("end" in a && "dim" in b) return `d${b.dim}=${a.end}`;
  return "constant";
}

/** A binder that a boundary term has gone under: a λ's term variable, or a tube's dimension (B5). */
type Local = "term" | "dim";

/** Checks the shape of each face of constructor `ci`, and that each face's term is a boundary term. */
export function checkBoundary(d: DataDecl, ci: number): void {
  const con = d.cons[ci];
  if (con === undefined) return;
  const nd = con.dims.length;
  if (nd === 0 && con.faces.length !== 0) bad(con, "it has a boundary but no dimension");
  const seen = new Set<string>();
  for (const f of con.faces) {
    const key = faceKey(f.cof, nd);
    if (key === null) {
      bad(con, "a face is ONE equation between its own dimensions and 0 or 1: no ∧, ∨ or other variable (signatures.md R4)");
    }
    if (key === "constant") bad(con, "a face whose equation always or never holds (i = i, 0 = 0, 0 = 1) says nothing");
    if (seen.has(key)) bad(con, "the same face is given twice");
    seen.add(key);
  }
  const g = new Grammar(d, ci, con);
  for (const f of con.faces) g.term([], f.body, 0);
}

class Grammar {
  private readonly d: DataDecl;
  private readonly ci: number;
  private readonly con: ConDecl;
  private readonly np: number;
  /** The face's context: the parameters, the fields, the dimensions. */
  private readonly depth: number;
  private readonly nd: number;

  constructor(d: DataDecl, ci: number, con: ConDecl) {
    this.d = d;
    this.ci = ci;
    this.con = con;
    this.np = d.params.length;
    this.nd = con.dims.length;
    this.depth = this.np + con.fields.length + this.nd;
  }

  private bad(why: string): never {
    return bad(this.con, `a boundary term ${why}`);
  }

  /** The field of this constructor that context level `l` is, if it is one. */
  private fieldAt(l: number): FieldDecl | undefined {
    return l >= this.np ? this.con.fields[l - this.np] : undefined;
  }

  /** What variable `i` names: a local binder, a level of the face's context, or nothing. */
  private level(locals: readonly Local[], i: number): { local: Local } | { level: number } | null {
    const local = locals[locals.length - 1 - i];
    if (local !== undefined) return { local };
    const l = this.depth - 1 - (i - locals.length);
    return l >= 0 ? { level: l } : null;
  }

  /** A dimension term: 0, 1 or one of the constructor's dimensions. */
  private isDim(locals: readonly Local[], t: Term): boolean {
    if (t.tag === "I0" || t.tag === "I1") return true;
    if (t.tag !== "Var") return false;
    const v = this.level(locals, t.index);
    if (v !== null && "local" in v) return v.local === "dim";
    return v !== null && v.level >= this.depth - this.nd;
  }

  private ownSort(sort: string): boolean {
    return this.d.sorts.some((s) => s.name === sort);
  }

  /** `e` mentions no recursive field and nothing of this declaration. */
  private mentions(e: Term, under: number): void {
    switch (e.tag) {
      case "Var":
        if (e.index >= under) {
          const l = this.depth + under - 1 - e.index;
          if (l < 0) this.bad("is ill-scoped: a variable past the parameters, fields and dimensions");
          if (this.fieldAt(l)?.tag === "rec") {
            this.bad("mentions a recursive field inside an external term; a recursive field stands only where a boundary term does (signatures.md R2)");
          }
        }
        return;
      case "DataTy":
      case "Elim":
        if (this.ownSort(e.sort)) this.bad("mentions a sort of this declaration inside an external term (R1)");
        return;
      case "Con":
      case "PCon":
        if (this.ownSort(e.sort)) this.bad("applies a constructor of this declaration inside an external term (R1)");
        break;
    }
    for (const [u, k] of subterms(e)) this.mentions(u, under + k);
  }

  /** `e` is an external term: a term, not a dimension, cofibration or proof. */
  private external(locals: readonly Local[], e: Term): void {
    const cofOrProof = ["CofEq", "CofAnd", "CofOr", "CofTop", "CofBot", "CofSym", "Prf"].includes(e.tag);
    if (cofOrProof || this.isDim(locals, e)) this.bad("has a dimension, a cofibration or * where an external term is wanted");
    this.mentions(e, locals.length);
  }

  /** The earlier constructor of this declaration that a head names. */
  private earlier(sort: string, name: string): ConDecl {
    const s = this.d.sorts.findIndex((x) => x.name === sort);
    if (s < 0) this.bad(`applies ${name}, a constructor of another declaration; only this declaration's earlier constructors build boundary terms`);
    const k = this.d.cons.findIndex((c) => c.name === name && c.sort === s);
    const c = this.d.cons[k];
    if (c === undefined || k >= this.ci) this.bad(`mentions ${name}; only EARLIER constructors may appear in a boundary`);
    return c;
  }

  private fields(locals: Local[], con: ConDecl, args: readonly Term[]): void {
    con.fields.forEach((f, k) => {
      const a = args[k];
      if (a === undefined) return;
      if (f.tag === "ext") this.external(locals, a);
      else this.term(locals, a, f.doms.length);
    });
  }

  /** B5's and B6's r′ and s′: 0, 1 or dimensions in scope. */
  private dims(locals: readonly Local[], rs: readonly Term[], what: string): void {
    for (const r of rs) if (!this.isDim(locals, r)) this.bad(`is an ${what} from or to what is neither a dimension in scope nor 0 or 1`);
  }

  /**
   * B5's type and B6's line: a sort of this declaration at its own levels and
   * parameters, then as many external index terms as the sort has; for an
   * fcoe the sort has at least one.
   */
  private sortAt(locals: readonly Local[], t: Term, what: "hcom" | "fcoe"): void {
    const { head, args } = spine(t);
    if (head.tag !== "DataTy" || !this.ownSort(head.sort)) this.bad(`is an ${what} at a type that is no sort of this declaration`);
    if (head.levels.length !== this.d.levelParams.length || !head.levels.every((l, k) => levelEq(l, levelParam(k)))) {
      this.bad(`is an ${what} at a sort at level arguments other than the declaration's own`);
    }
    const sort = this.d.sorts.find((s) => s.name === head.sort);
    const n = sort?.indices.length ?? 0;
    if (what === "fcoe" && n === 0) this.bad("is an fcoe along a sort that has no indices");
    if (args.length !== this.np + n) this.bad(`is an ${what} at ${head.sort} with ${args.length - this.np} index term(s); it has ${n}`);
    args.slice(0, this.np).forEach((p, k) => {
      const v = p.tag === "Var" ? this.level(locals, p.index) : null;
      if (v === null || !("level" in v) || v.level !== k) this.bad(`is an ${what} at a sort at parameters other than the declaration's own, in order`);
    });
    for (const e of args.slice(this.np)) this.external(locals, e);
  }

  /** B5's ψ: external in what it mentions, and no proposition symbol; the walk asks the rest. */
  private tubeCof(locals: readonly Local[], phi: Term): void {
    const symbol = (t: Term): boolean => t.tag === "CofSym" || subterms(t).some(([u]) => symbol(u));
    if (symbol(phi)) this.bad("has a tube on a proposition symbol");
    this.mentions(phi, locals.length);
  }

  /** `m` is a boundary term that takes `length` more arguments. */
  term(locals: Local[], m: Term, length: number): void {
    const { head, args } = spine(m);
    if (head.tag === "Var") {
      const v = this.level(locals, head.index);
      const field = v !== null && "level" in v ? this.fieldAt(v.level) : undefined;
      if (field?.tag === "rec" && v !== null && "level" in v && v.level < this.np + this.con.fields.length) {
        if (args.length + length !== field.doms.length) {
          this.bad(`gives a recursive field of ${field.doms.length} domain(s) ${args.length} argument(s) where ${length} more are taken`);
        }
        for (const a of args) this.external(locals, a);
        return;
      }
    }
    if (length !== 0 && head.tag !== "Lam") {
      this.bad(`stands at a recursive field that takes ${length} argument(s), where only a λ or a recursive field that takes as many may stand`);
    }
    switch (head.tag) {
      case "Con": {
        if (args.length !== 0) break;
        const con = this.earlier(head.sort, head.con);
        if (con.dims.length !== 0) {
          return fail("ConstructorArity", `constructor ${this.con.name}: ${con.name} has dimensions; in a boundary it is the constant ${con.name}{ℓ̄} applied to the parameters, its fields and its dimensions`);
        }
        if (head.args.length !== con.fields.length) {
          return fail("ConstructorArity", `constructor ${this.con.name}: ${con.name} is applied to ${head.args.length} field(s); it takes ${con.fields.length}`);
        }
        return this.fields(locals, con, head.args);
      }
      case "PCon": {
        const con = this.earlier(head.sort, head.con);
        if (con.dims.length === 0) {
          return fail("ConstructorArity", `constructor ${this.con.name}: ${con.name} has no dimensions; it is applied to exactly its fields`);
        }
        const nlp = this.d.levelParams.length;
        if (head.levels.length !== nlp) {
          return fail("LevelArity", `constructor ${this.con.name}: ${con.name} takes the declaration's ${nlp} level argument(s), not ${head.levels.length}`);
        }
        if (!head.levels.every((l, k) => levelEq(l, levelParam(k)))) {
          this.bad(`applies ${con.name} at level arguments other than the declaration's own`);
        }
        const want = this.np + con.fields.length + con.dims.length;
        if (args.length !== want) {
          return fail("ConstructorArity", `constructor ${this.con.name}: in a boundary ${con.name} takes exactly its ${this.np} parameter(s), ${con.fields.length} field(s) and ${con.dims.length} dimension(s), not ${args.length} argument(s)`);
        }
        args.slice(0, this.np).forEach((p, k) => {
          const v = p.tag === "Var" ? this.level(locals, p.index) : null;
          if (v === null || !("level" in v) || v.level !== k) {
            this.bad(`applies ${con.name} at parameters other than the declaration's own, in order (R3)`);
          }
        });
        this.fields(locals, con, args.slice(this.np));
        for (const r of args.slice(this.np + con.fields.length)) {
          if (!this.isDim(locals, r)) this.bad(`applies ${con.name} at a dimension that is neither a dimension in scope nor 0 or 1`);
        }
        return;
      }
      case "Lam": {
        if (args.length !== 0) break;
        if (length === 0) this.bad("is a λ where an element of the sort is wanted");
        locals.push("term");
        try {
          this.term(locals, head.body, length - 1);
        } finally {
          locals.pop();
        }
        return;
      }
      case "HCom": {
        // B5: hcom r′ s′ (X_τ p̄ δ̄) [ψ ↦ y. m′ | …] m
        if (args.length !== 0) break;
        this.dims(locals, [head.r, head.s], "hcom");
        this.sortAt(locals, head.type, "hcom");
        for (const u of head.tubes) {
          this.tubeCof(locals, u.cof);
          locals.push("dim");
          try {
            this.term(locals, u.body, 0);
          } finally {
            locals.pop();
          }
        }
        return this.term(locals, head.cap, 0);
      }
      case "FCoe": {
        // B6: fcoe r′ s′ (z. X_τ p̄ δ̄(z)) m, at a sort with indices
        if (args.length !== 0) break;
        this.dims(locals, [head.r, head.s], "fcoe");
        locals.push("dim");
        try {
          this.sortAt(locals, head.line, "fcoe");
        } finally {
          locals.pop();
        }
        return this.term(locals, head.arg, 0);
      }
    }
    this.bad("is not in the boundary grammar: a recursive field at external terms, an earlier constructor at external and boundary terms, or a λ over an external term");
  }
}
