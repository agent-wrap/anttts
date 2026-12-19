/**
 * A dimension substituted in a value: v[w/z], where z is a dimension
 * variable. The Kan rules at V types and composites (universe.ts) read the
 * parts of a line's type at its fresh dimension z, and need those same
 * parts at the line's ends and at other dimensions: as AnTT does, they are
 * substituted, not read again from the line, where the type may compute in
 * another way (`Helix (loop z)` is a V type, `Helix (loop 0)` is ℤ).
 *
 * Substitution commutes with computation, so it goes into closures, delayed
 * values and unfoldings lazily, and a Kan operation is built again with its
 * parts substituted, where it may now compute. Values that are shared stay
 * shared.
 */

import type { Branch } from "./cof.ts";
import { internal } from "./error.ts";
import { elimFrame, force, later } from "./eval.ts";
import type { Globals } from "./globals.ts";
import { coe, fcoe, hcom, tcoe } from "./kan.ts";
import {
  Lazy,
  fn,
  type BoxSideVal,
  type Clo,
  type ExtVal,
  type Frame,
  type Head,
  type LamSort,
  type Line,
  type Scope,
  type SplitFace,
  type SubVal,
  type Tube,
  type Val,
} from "./value.ts";

/** The substitution [w/z] on values, tubes and lines. */
export interface DimSubst {
  readonly val: (v: Val) => Val;
  readonly tube: (t: Tube) => Tube;
  readonly line: (l: Line) => Line;
}

const isVar = (v: Val, level: number): boolean => v.tag === "Neu" && v.head.tag === "Var" && v.head.level === level && v.spine.length === 0;

export function dimSubst(g: Globals, z: Val, w: Val): DimSubst {
  const zv = force(z);
  if (zv.tag !== "Neu" || zv.head.tag !== "Var") return internal("a substitution for what is not a dimension variable");
  const level = zv.head.level;
  if (isVar(force(w), level)) return { val: (v) => v, tube: (t) => t, line: (l) => l };
  // what a value computes to depends on the branch (a Kan head rebuilt here may compute under a face),
  // and closures that keep this substitution are read later under other branches
  const memos = new WeakMap<Branch, WeakMap<Val, Val>>();

  const val = (v: Val): Val => {
    let memo = memos.get(g.branch);
    if (memo === undefined) {
      memo = new WeakMap();
      memos.set(g.branch, memo);
    }
    const known = memo.get(v);
    if (known !== undefined) return known;
    const r = go(v);
    memo.set(v, r);
    return r;
  };
  const lazy = (v: Val): Val => (v.tag === "Thunk" ? val(v) : later(g, () => val(v)));
  const thunk = (f: () => Val): (() => Val) => () => val(f());
  const tube = (t: Tube): Tube => ({ cof: val(t.cof), name: t.name, body: (y) => val(t.body(y)) });
  const line = (l: Line): Line => ({ name: l.name, at: (y) => val(l.at(y)) });
  const face = (f: SplitFace): SplitFace => ({ cof: val(f.cof), body: thunk(f.body) });
  const scope = (s: Scope): Scope => ({ env: s.env.map(lazy), levels: s.levels });
  const clo = (c: Clo): Clo => (c.tag === "Term" ? { tag: "Term", scope: scope(c.scope), body: c.body } : fn((x) => val(c.fn(x))));
  const sort = (s: LamSort): LamSort => (s.tag === "Prf" ? { tag: "Prf", cof: val(s.cof) } : s);
  const ext = (e: ExtVal): ExtVal => val(e) as ExtVal;
  const side = (b: BoxSideVal): BoxSideVal => ({ cof: val(b.cof), name: b.name, tube: (y) => val(b.tube(y)), side: thunk(b.side) });

  const frame = (f: Frame): Frame => {
    switch (f.tag) {
      case "App":
        return { tag: "App", arg: lazy(f.arg) };
      case "Proj":
        return f;
      case "Elim":
        return { tag: "Elim", sort: f.sort, levels: f.levels, args: f.args.map(lazy) };
      case "ExtApp":
        return { tag: "ExtApp", dims: f.dims.map(val), ext: f.ext === null ? null : ext(f.ext) };
      case "OutS":
        return { tag: "OutS", sub: f.sub === null ? null : (val(f.sub) as SubVal) };
      case "VProj":
        return { tag: "VProj", r: val(f.r), a: thunk(f.a), b: val(f.b), e: thunk(f.e) };
      case "Cap":
        return { tag: "Cap", r: val(f.r), s: val(f.s), type: val(f.type), tubes: f.tubes.map(tube) };
    }
  };

  /** The head, substituted: a value, since a Kan operation may now compute. */
  const head = (h: Head): Val => {
    switch (h.tag) {
      case "Var":
        return h.level === level ? w : { tag: "Neu", head: h, spine: [] };
      case "Const":
        return { tag: "Neu", head: h, spine: [] };
      case "Coe":
        return coe(g, val(h.r), val(h.s), line(h.line), lazy(h.arg));
      case "FCoe":
        return fcoe(g, val(h.r), val(h.s), line(h.line), lazy(h.arg));
      case "TCoe":
        return tcoe(g, val(h.r), val(h.s), line(h.line), h.indices.map(lazy), lazy(h.arg));
      case "HCom":
        return hcom(g, val(h.r), val(h.s), val(h.type), h.tubes.map(tube), lazy(h.cap));
    }
  };

  const go = (v: Val): Val => {
    switch (v.tag) {
      case "Type":
      case "I":
      case "F":
      case "I0":
      case "I1":
      case "CofTop":
      case "CofBot":
      case "CofSym":
      case "Prf":
        return v;
      case "Thunk":
        return later(g, () => val(force(v)));
      case "Pi":
        return { tag: "Pi", name: v.name, dom: val(v.dom), cod: clo(v.cod) };
      case "Lam":
        return { tag: "Lam", name: v.name, sort: sort(v.sort), body: clo(v.body) };
      case "ELam":
        return { tag: "ELam", name: v.name, body: clo(v.body) };
      case "RecTy":
        return { tag: "RecTy", names: v.names, scope: scope(v.scope), types: v.types };
      case "Rec":
        return { tag: "Rec", fields: v.fields.map(([n, x]) => [n, lazy(x)] as const) };
      case "Former":
        return { tag: "Former", kind: v.kind, name: v.name, levels: v.levels, args: v.args.map(lazy) };
      case "Con": {
        const args = v.args.map(lazy);
        if (v.path === undefined) return { tag: "Con", sort: v.sort, con: v.con, args };
        const p = v.path;
        return {
          tag: "Con",
          sort: v.sort,
          con: v.con,
          args,
          path: { levels: p.levels, params: p.params.map(lazy), dims: p.dims.map(val), faces: p.faces.map(face) },
        };
      }
      case "Neu":
        return v.spine.reduce((acc, f) => elimFrame(g, acc, frame(f)), head(v.head));
      case "Glued": {
        const unfolded = v.unfolded;
        return { tag: "Glued", name: v.name, levels: v.levels, spine: v.spine.map(frame), unfolded: new Lazy(g, () => val(force(unfolded.get()))) };
      }
      case "CofEq":
      case "CofAnd":
      case "CofOr":
        return { tag: v.tag, left: val(v.left), right: val(v.right) };
      case "PrfTy":
        return { tag: "PrfTy", cof: val(v.cof) };
      case "Split":
        return { tag: "Split", faces: v.faces.map(face) };
      case "ExtTy":
        return {
          tag: "ExtTy",
          names: v.names,
          family: (dims) => val(v.family(dims)),
          faces: (dims) => v.faces(dims).map(face),
        };
      case "SubTy":
        return { tag: "SubTy", type: val(v.type), cof: val(v.cof), bdry: thunk(v.bdry) };
      case "InS":
        return { tag: "InS", term: lazy(v.term) };
      case "VTy":
        return { tag: "VTy", r: val(v.r), a: thunk(v.a), b: val(v.b), e: thunk(v.e) };
      case "VIn":
        return { tag: "VIn", r: val(v.r), a: thunk(v.a), b: val(v.b), e: thunk(v.e), u: thunk(v.u), v: val(v.v) };
      case "Box":
        return { tag: "Box", r: val(v.r), s: val(v.s), type: val(v.type), sides: v.sides.map(side), cap: lazy(v.cap) };
    }
  };

  return { val, tube, line };
}
