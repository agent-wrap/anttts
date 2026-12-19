/**
 * The Kan operations (cubical.md, "The Kan operations"; theory.md §8;
 * kan-data.md): coercion `coe` along a line of types, homogeneous
 * composition `hcom`, and for data types the fibre coercion `fcoe` and the
 * total-space coercion `tcoe`. Each computes by the head form of its type:
 *
 *   coe at Type ℓ        the argument
 *   coe at Π             λx. coe r s (z. B(z, coe s z A x)) (f (coe s r A x))
 *   coe at a record      each field along its type at the earlier fields' coercions (mcoe)
 *   coe at Ext           ⟨ī⟩ com r s (z. A ī) [faces ↦ z. bdry] (e @ ī); a plain coe when it has no faces
 *   coe at data          G3 to G8 below
 *   hcom at Π            λx. hcom (B x) [φ ↦ z. t z x] (f x)
 *   hcom at a record     the first field by hcom, each later one by com along the earlier fillers
 *   hcom at Ext          ⟨ī⟩ hcom (A ī) [faces ↦ _. bdry | φ ↦ z. t z @ ī] (e @ ī)
 *   hcom at data         G1, G2
 *
 * Where the type is neutral the operation does not compute: it is a neutral
 * value whose head is the operation (value.ts), tried again in each new
 * branch, because a stronger branch may make the type a former, or make
 * r = s, or make a tube's face hold.
 *
 * A step function returns `null` where the operation does not compute;
 * the function of the same name without "Step" then makes the neutral.
 */

import { at, internal } from "./error.ts";
import { clauses, holds } from "./cof.ts";
import { dimEq } from "./conv.ts";
import { conFieldType, conIndices, dataView, recordFields } from "./data.ts";
import {
  apply,
  applyAll,
  dataType,
  eliminate,
  evaluate,
  extApp,
  inst,
  later,
  pathCon,
  proj,
  system,
  whnf,
} from "./eval.ts";
import type { ConDecl, DataItem, Globals } from "./globals.ts";
import type { Level } from "./level.ts";
import { subterms, type Term } from "./term.ts";
import { coeComposite, coeV, compositeHead, hcomComposite, hcomV } from "./universe.ts";
import {
  INTERVAL,
  TERM,
  fn,
  variable,
  type ExtVal,
  type Head,
  type KanHead,
  type Line,
  type Tube,
  type Val,
} from "./value.ts";

/** A dimension that no context and no branch has, to look at a line's shape. */
function freshDim(g: Globals): Val {
  return variable(g.freshDimLevel(), INTERVAL);
}

type Unmemo<H> = H extends unknown ? Omit<H, "memo"> : never;

function neutral(g: Globals, head: Unmemo<KanHead>): Val {
  return { tag: "Neu", head: { ...head, memo: { branch: g.branch } } as Head, spine: [] };
}

/** What a Kan head computes to in the current branch, or `null` if it still does not. */
export function kanStep(g: Globals, h: KanHead): Val | null {
  switch (h.tag) {
    case "Coe":
      return coeStep(g, h.r, h.s, h.line, h.arg);
    case "HCom":
      return hcomStep(g, h.r, h.s, h.type, h.tubes, h.cap);
    case "FCoe":
      return fcoeStep(g, h.r, h.s, h.line, h.arg);
    case "TCoe":
      return tcoeStep(g, h.r, h.s, h.line, h.indices, h.arg);
  }
}

/** The type of a Kan head (its operation's type). */
export function kanHeadType(g: Globals, h: KanHead): Val {
  switch (h.tag) {
    case "Coe":
    case "FCoe":
      return h.line.at(h.s);
    case "HCom":
      return h.type;
    case "TCoe":
      return landType(g, h.line, h.r, h.s, h.indices);
  }
}

// ---------------------------------------------------------------- declarations

/** Plain: no constructor has dimensions and no sort has indices (kan-data.md §20). */
export function isPlain(data: DataItem): boolean {
  return data.cons.every((c) => c.dims.length === 0) && data.sorts.every((s) => s.indices.length === 0);
}

/** Closed: no parameters and no indices; coe along a line of it is the identity (G3). */
export function isClosed(data: DataItem): boolean {
  return data.params.length === 0 && data.sorts.every((s) => s.indices.length === 0);
}

/** Whether `t`, under `depth` variables, has a free variable whose level is in [lo, hi). */
function mentions(t: Term, depth: number, lo: number, hi: number, under = 0): boolean {
  if (t.tag === "Var") {
    if (t.index < under) return false;
    const level = depth - 1 - (t.index - under);
    return level >= lo && level < hi;
  }
  return subterms(t).some(([u, k]) => mentions(u, depth, lo, hi, under + k));
}

/**
 * The mark of field k of a constructor (theory-data.md R13, "Marks"): `com`
 * when the field's written type mentions an earlier external field, else
 * `hcom`. A domain's own binder is not a field.
 */
function fieldByCom(data: DataItem, con: ConDecl, k: number): boolean {
  const np = data.params.length;
  const exts = con.fields.slice(0, k).filter((f) => f.tag === "ext").length;
  const field = at(con.fields, k);
  if (field.tag === "ext") return mentions(field.type, np + exts, np, np + exts);
  const doms = field.doms.some((d, j) => mentions(d.type, np + exts + j, np, np + exts));
  return doms || field.indices.some((t) => mentions(t, np + exts + field.doms.length, np, np + exts));
}

// ---------------------------------------------------------------- coe

/** coe r s (z. A) t. */
export function coe(g: Globals, r: Val, s: Val, line: Line, arg: Val): Val {
  return coeStep(g, r, s, line, arg) ?? neutral(g, { tag: "Coe", r, s, line, arg });
}

export function coeStep(g: Globals, r: Val, s: Val, line: Line, arg: Val): Val | null {
  g.tick();
  if (dimEq(g, r, s)) return arg;
  const z = freshDim(g);
  const ty = whnf(g, line.at(z));
  switch (ty.tag) {
    case "Type":
      return arg;
    case "VTy":
      return coeV(g, r, s, arg, ty, z);
    case "Neu": {
      const head = compositeHead(g, ty);
      return head === null ? null : coeComposite(g, r, s, line, arg, head, z);
    }
    case "Pi":
      return coePi(g, r, s, line, arg);
    case "RecTy":
      return coeRecord(g, r, s, line, arg);
    case "ExtTy":
      return coeExt(g, r, s, line, arg, ty);
    case "Former":
      if (ty.kind === "record") return coeRecord(g, r, s, line, arg);
      if (ty.kind === "data" && dataView(g, ty) !== null) return coeData(g, r, s, line, arg, ty);
      return null;
    default:
      return null;
  }
}

/** The line's type at w, in head form, which must have the tag `tag`. */
function shape<T extends Val["tag"]>(g: Globals, line: Line, w: Val, tag: T): Val & { tag: T } {
  const v = whnf(g, line.at(w));
  return v.tag === tag ? (v as Val & { tag: T }) : internal(`a line of ${tag} is a ${v.tag} at one of its dimensions`);
}

/** λx. coe r s (z. B(z, coe s z (z. A) x)) (f (coe s r (z. A) x)). */
function coePi(g: Globals, r: Val, s: Val, line: Line, f: Val): Val {
  const dom: Line = { name: line.name, at: (w) => shape(g, line, w, "Pi").dom };
  return {
    tag: "Lam",
    name: shape(g, line, s, "Pi").name,
    sort: TERM,
    body: fn((x) => {
      // lazily: each level of a nested Π would otherwise coerce again along every outer level
      const cod: Line = { name: line.name, at: (z) => inst(g, shape(g, line, z, "Pi").cod, later(g, () => coe(g, s, z, dom, x))) };
      return coe(g, r, s, cod, apply(g, f, later(g, () => coe(g, s, r, dom, x))));
    }),
  };
}

/**
 * mcoe (Cavallo and Harper): the coercion of a tuple from r to s along a
 * line of telescopes. Entry k moves along its type at the earlier entries'
 * coercions to the same point: `type(z, k, earlier)`.
 */
export function mcoe(
  g: Globals,
  r: Val,
  s: Val,
  name: string,
  type: (z: Val, k: number, earlier: readonly Val[]) => Val,
  entries: readonly Val[],
): Val[] {
  const movedTo = (k: number, w: Val): Val => {
    const line: Line = {
      name,
      at: (z) => type(z, k, entries.slice(0, k).map((_, j) => later(g, () => movedTo(j, z)))),
    };
    return coe(g, r, w, line, at(entries, k));
  };
  return entries.map((_, k) => later(g, () => movedTo(k, s)));
}

function coeRecord(g: Globals, r: Val, s: Val, line: Line, arg: Val): Val {
  const fieldsAt = (z: Val) => recordFields(g, line.at(z)) ?? internal("a line of records is no record at one of its dimensions");
  const names = fieldsAt(r).names;
  const moved = mcoe(g, r, s, line.name, (z, k, earlier) => fieldsAt(z).type(k, earlier), names.map((n) => proj(g, arg, n)));
  return { tag: "Rec", fields: names.map((n, k) => [n, at(moved, k)] as const) };
}

/** ⟨ī⟩ v ī: an abstraction over as many dimensions as `names`. */
function cube(names: readonly string[], body: (dims: readonly Val[]) => Val): Val {
  const go = (k: number, dims: readonly Val[]): Val => {
    const name = names[k];
    if (name === undefined) return body(dims);
    return { tag: "ELam", name, body: fn((i) => go(k + 1, [...dims, i])) };
  };
  return go(0, []);
}

/** ⟨ī⟩ com r s (z. A ī) [faces of the type ↦ z. its boundary] (e @ ī); a plain coe when it has no faces. */
function coeExt(g: Globals, r: Val, s: Val, line: Line, e: Val, generic: ExtVal): Val {
  const ext = (w: Val): ExtVal => shape(g, line, w, "ExtTy");
  const free = generic.faces(generic.names.map(() => freshDim(g))).length === 0;
  return cube(generic.names, (dims) => {
    const family: Line = { name: line.name, at: (w) => ext(w).family(dims) };
    const start = ext(r);
    const moved = coe(g, r, s, family, extApp(g, e, dims, start));
    if (free) return moved;
    // a face of an extension type mentions only its own dimensions, so it is one along the line;
    // the line's type at y may spell its faces otherwise (another order, other unions), so a tube
    // reads the boundary at y as a system, by the face that holds where it is read (AnTT's `bdry`),
    // and not by its place
    const tubes: Tube[] = start.faces(dims).map((f) => ({
      cof: f.cof,
      name: line.name,
      body: (y) => coe(g, y, s, family, system(g, ext(y).faces(dims))),
    }));
    return hcom(g, r, s, ext(s).family(dims), tubes, moved);
  });
}

// ---------------------------------------------------------------- coe at data types

/** The data type at w of a line of data types, at all its arguments. */
function dataAt(g: Globals, line: Line, w: Val): Val & { tag: "Former" } {
  return shape(g, line, w, "Former");
}

/**
 * G3 to G5: the identity on a closed declaration; at a sort with no indices
 * the total-space coercion; else (G4)
 *   fcoe r s (z. X p̄(s) mcoe^{z⇝s}(ē(z))) (tcoe r s (z. X p̄(z)) ⟨ē(r)⟩ t).
 */
function coeData(g: Globals, r: Val, s: Val, line: Line, arg: Val, generic: Val & { tag: "Former" }): Val | null {
  const ref = g.sort(generic.name) ?? internal(`no sort ${generic.name}`);
  if (isClosed(ref.data)) return arg;
  const np = ref.data.params.length;
  const family: Line = {
    name: line.name,
    at: (w) => {
      const d = dataAt(g, line, w);
      return { tag: "Former", kind: "data", name: d.name, levels: d.levels, args: d.args.slice(0, np) };
    },
  };
  if (at(ref.data.sorts, ref.sort).indices.length === 0) return tcoeStep(g, r, s, family, [], arg);
  const indicesAt = (w: Val): Val[] => dataAt(g, line, w).args.slice(np);
  const fibre: Line = { name: line.name, at: (z) => landType(g, family, z, s, indicesAt(z)) };
  return fcoe(g, r, s, fibre, tcoe(g, r, s, family, indicesAt(r), arg));
}

/** The parameters, levels and declaration of a family line at w (a sort applied to its parameters). */
function familyAt(g: Globals, family: Line, w: Val): { data: DataItem; sort: number; name: string; levels: readonly Level[]; params: readonly Val[] } {
  const f = shape(g, family, w, "Former");
  const ref = g.sort(f.name) ?? internal(`no sort ${f.name}`);
  return { ...ref, name: f.name, levels: f.levels, params: f.args };
}

/** `X p̄(s) mcoe^{r⇝s}(ē)`, the type of tcoe r s (z. X p̄(z)) ⟨ē⟩ t (kan-data.md R12). */
export function landType(g: Globals, family: Line, r: Val, s: Val, indices: readonly Val[]): Val {
  const end = familyAt(g, family, s);
  const tele = at(end.data.sorts, end.sort).indices;
  const type = (z: Val, k: number, earlier: readonly Val[]): Val => {
    const f = familyAt(g, family, z);
    return evaluate(g, { env: [...f.params, ...earlier.slice(0, k)], levels: f.levels }, at(tele, k).type);
  };
  return dataType(end.name, end.levels, [...end.params, ...mcoe(g, r, s, family.name, type, indices)]);
}

/** fcoe r s (z. X p̄ ē(z)) t: the argument where r = s or the sort has no indices; else a value of its own. */
export function fcoe(g: Globals, r: Val, s: Val, line: Line, arg: Val): Val {
  return fcoeStep(g, r, s, line, arg) ?? neutral(g, { tag: "FCoe", r, s, line, arg });
}

export function fcoeStep(g: Globals, r: Val, s: Val, line: Line, arg: Val): Val | null {
  g.tick();
  if (dimEq(g, r, s)) return arg;
  const view = dataView(g, line.at(freshDim(g)));
  if (view !== null && at(view.data.sorts, view.sort).indices.length === 0) return arg;
  return null;
}

/** tcoe r s (z. X p̄(z)) ⟨ē⟩ t; with no indices it is coe. */
export function tcoe(g: Globals, r: Val, s: Val, family: Line, indices: readonly Val[], arg: Val): Val {
  if (indices.length === 0) return coe(g, r, s, family, arg);
  return tcoeStep(g, r, s, family, indices, arg) ?? neutral(g, { tag: "TCoe", r, s, line: family, indices, arg });
}

/** The element as a formal hcom (G2) or fcoe, which `tcoe` and eliminators go through. */
function formal(g: Globals, v: Val): KanHead | null {
  if (v.tag !== "Neu" || v.spine.length !== 0) return null;
  const h = v.head;
  if (h.tag === "FCoe") return h;
  if (h.tag !== "HCom") return null;
  const view = dataView(g, h.type);
  return view !== null && !isPlain(view.data) ? h : null;
}

/** G6, G7, G8: through a formal hcom, through an fcoe, and on a constructor; `null` on a neutral. */
export function tcoeStep(g: Globals, r: Val, s: Val, family: Line, indices: readonly Val[], arg: Val): Val | null {
  g.tick();
  if (dimEq(g, r, s)) return arg;
  const x = whnf(g, arg);
  const along = (e: readonly Val[], t: Val): Val => tcoe(g, r, s, family, e, t);
  if (x.tag === "Neu") {
    const h = formal(g, x);
    if (h?.tag === "HCom") {
      // G6: hcom u v (X p̄(s) mcoe(ē)) (tcoe … w) [φ ↦ j. tcoe … (N j)]
      const tubes = h.tubes.map((t) => ({ cof: t.cof, name: t.name, body: (j: Val) => along(indices, t.body(j)) }));
      return hcom(g, h.r, h.s, landType(g, family, r, s, indices), tubes, along(indices, h.cap));
    }
    if (h?.tag === "FCoe") {
      // G7: fcoe u v (y. X p̄(s) mcoe(ē(y))) (tcoe … ⟨ē(u)⟩ w)
      const fibreIndices = (y: Val): Val[] => (dataView(g, h.line.at(y)) ?? internal("an fcoe along no data type")).indices.slice();
      const line: Line = { name: h.line.name, at: (y) => landType(g, family, r, s, fibreIndices(y)) };
      return fcoe(g, h.r, h.s, line, along(fibreIndices(h.r), h.arg));
    }
    return null;
  }
  if (x.tag !== "Con") return null;
  return tcoeCon(g, r, s, family, indices, x);
}

/**
 * G8, on a constructor c x̄ (with dimensions r̄ if it has them). With
 * x̄^w = mcoe^{r⇝w}(x̄) and L(z) = X p̄(s) mcoe^{z⇝s}(ē[p̄(z), x̄^z]):
 *
 *   hcom^{s⇝r}_{X p̄(s) mcoe(ē)} [ξ ↦ y. fcoe^{y⇝r}_L (tcoe^{y⇝s} (c p̄(y) x̄^y r̄))] (fcoe^{s⇝r}_L (c p̄(s) x̄^s r̄))
 *
 * the hcom only for a constructor that has faces; with no indices every
 * fcoe is its argument and tcoe is coe.
 */
function tcoeCon(g: Globals, r: Val, s: Val, family: Line, indices: readonly Val[], x: Val & { tag: "Con" }): Val {
  const ref = g.con(x.sort, x.con) ?? internal(`no constructor ${x.sort}.${x.con}`);
  const fieldsAt = (y: Val): Val[] => {
    const type = (w: Val, k: number, earlier: readonly Val[]): Val => {
      const f = familyAt(g, family, w);
      return conFieldType(g, f.data, f.levels, ref.decl, f.params, earlier, k);
    };
    return mcoe(g, r, y, family.name, type, x.args);
  };
  const stage = (y: Val): Val => {
    const f = familyAt(g, family, y);
    const fields = fieldsAt(y);
    if (x.path === undefined) return { tag: "Con", sort: x.sort, con: x.con, args: fields };
    return pathCon(g, x.sort, ref.decl, f.levels, f.params, fields, x.path.dims);
  };
  const target = (y: Val): Val[] => {
    const f = familyAt(g, family, y);
    return conIndices(g, f.levels, ref.decl, f.params, fieldsAt(y));
  };
  const fibre: Line = { name: family.name, at: (z) => landType(g, family, z, s, target(z)) };
  const into = (y: Val, t: Val): Val => (indices.length === 0 ? t : fcoe(g, y, r, fibre, t));
  const start = into(s, stage(s));
  const faces = x.path?.faces ?? [];
  if (faces.length === 0) return start;
  const tubes: Tube[] = faces.map((f) => ({
    cof: f.cof,
    name: "y",
    body: (y) => into(y, tcoe(g, y, s, family, indices.length === 0 ? [] : target(y), stage(y))),
  }));
  return hcom(g, s, r, landType(g, family, r, s, indices), tubes, start);
}

// ---------------------------------------------------------------- hcom

/** hcom r s A [tubes] a. */
export function hcom(g: Globals, r: Val, s: Val, type: Val, tubes: readonly Tube[], cap: Val): Val {
  return hcomStep(g, r, s, type, tubes, cap) ?? neutral(g, { tag: "HCom", r, s, type, tubes, cap });
}

/** com r s (z. A) [φ ↦ y. t] a = hcom r s A(s) [φ ↦ y. coe y s A (t y)] (coe r s A a). */
export function com(g: Globals, r: Val, s: Val, line: Line, tubes: readonly Tube[], cap: Val): Val {
  const moved = tubes.map((t) => ({ cof: t.cof, name: t.name, body: (y: Val) => coe(g, y, s, line, t.body(y)) }));
  return hcom(g, r, s, line.at(s), moved, coe(g, r, s, line, cap));
}

export function hcomStep(g: Globals, r: Val, s: Val, type: Val, tubes: readonly Tube[], cap: Val): Val | null {
  g.tick();
  if (dimEq(g, r, s)) return cap;
  for (const t of tubes) if (holds(g.branch, t.cof)) return t.body(s);
  const ty = whnf(g, type);
  switch (ty.tag) {
    case "VTy":
      return hcomV(g, r, s, ty, tubes, cap);
    case "Neu": {
      const head = compositeHead(g, ty);
      return head === null ? null : hcomComposite(g, r, s, head, tubes, cap);
    }
    case "Pi":
      return {
        tag: "Lam",
        name: ty.name,
        sort: TERM,
        body: fn((x) => {
          const inner = tubes.map((t) => ({ cof: t.cof, name: t.name, body: (y: Val) => apply(g, t.body(y), x) }));
          return hcom(g, r, s, inst(g, ty.cod, x), inner, apply(g, cap, x));
        }),
      };
    case "RecTy":
      return hcomRecord(g, r, s, ty, tubes, cap);
    case "ExtTy":
      return cube(ty.names, (dims) => {
        const own: Tube[] = ty.faces(dims).map((f) => ({ cof: f.cof, name: "_", body: () => f.body() }));
        const inner = tubes.map((t) => ({ cof: t.cof, name: t.name, body: (y: Val) => extApp(g, t.body(y), dims, ty) }));
        return hcom(g, r, s, ty.family(dims), [...own, ...inner], extApp(g, cap, dims, ty));
      });
    case "Former": {
      if (ty.kind === "record") return hcomRecord(g, r, s, ty, tubes, cap);
      const view = ty.kind === "data" ? dataView(g, ty) : null;
      if (view === null || !isPlain(view.data)) return null;
      return hcomPlain(g, r, s, ty, tubes, cap);
    }
    default:
      return null;
  }
}

/** The name of the line a field is composed along: the tubes', else z for a record and j for a constructor. */
const fillName = (tubes: readonly Tube[], dflt: string): string => tubes[0]?.name ?? dflt;

/** The record of the fillers: the first field by hcom, each later one by com along the earlier fillers. */
function hcomRecord(g: Globals, r: Val, s: Val, ty: Val, tubes: readonly Tube[], cap: Val): Val {
  const fields = recordFields(g, ty) ?? internal("hcom at a record type that has no fields");
  const filler = (k: number, z: Val): Val => {
    const name = at(fields.names, k);
    const parts = tubes.map((t) => ({ cof: t.cof, name: t.name, body: (y: Val) => proj(g, t.body(y), name) }));
    const line: Line = {
      name: fillName(tubes, "z"),
      at: (w) => fields.type(k, fields.names.slice(0, k).map((_, j) => later(g, () => filler(j, w)))),
    };
    if (k === 0) return hcom(g, r, z, line.at(z), parts, proj(g, cap, name));
    return com(g, r, z, line, parts, proj(g, cap, name));
  };
  return { tag: "Rec", fields: fields.names.map((n, k) => [n, later(g, () => filler(k, s))] as const) };
}

/**
 * G1: at a plain declaration, when the cap and every tube (in each clause
 * of its face, at a fresh dimension) are the same constructor, that
 * constructor at the fields' fillers: each field by com when its mark says
 * so, else by hcom at its type. Otherwise the hcom does not compute.
 */
function hcomPlain(g: Globals, r: Val, s: Val, ty: Val, tubes: readonly Tube[], cap: Val): Val | null {
  const c = whnf(g, cap);
  if (c.tag !== "Con") return null;
  const same = (v: Val): boolean => v.tag === "Con" && v.sort === c.sort && v.con === c.con;
  for (const t of tubes) {
    for (const cl of clauses(g, g.branch, t.cof)) {
      if (!g.withBranch(cl.branch, () => same(whnf(g, t.body(freshDim(g)))))) return null;
    }
  }
  const view = dataView(g, ty) ?? internal("hcom at a data type that is not applied to all its arguments");
  const ref = g.con(c.sort, c.con) ?? internal(`no constructor ${c.sort}.${c.con}`);
  const fieldOf = (v: Val, k: number): Val => {
    const w = whnf(g, v);
    return w.tag === "Con" ? at(w.args, k) : internal("a tube of a structural hcom is no longer its constructor");
  };
  const filler = (k: number, z: Val): Val => {
    const parts = tubes.map((t) => ({ cof: t.cof, name: t.name, body: (y: Val) => fieldOf(t.body(y), k) }));
    const typeAt = (earlier: readonly Val[]): Val => conFieldType(g, view.data, view.levels, ref.decl, view.params, earlier, k);
    if (!fieldByCom(view.data, ref.decl, k)) return hcom(g, r, z, typeAt(c.args), parts, at(c.args, k));
    const line: Line = {
      name: fillName(tubes, "j"),
      at: (w) => typeAt(c.args.slice(0, k).map((_, j) => later(g, () => filler(j, w)))),
    };
    return com(g, r, z, line, parts, at(c.args, k));
  };
  return { tag: "Con", sort: c.sort, con: c.con, args: c.args.map((_, k) => later(g, () => filler(k, s))) };
}

// ---------------------------------------------------------------- eliminators on formal values

/**
 * E3 and E4 (kan-data.md): an eliminator on a formal hcom at a declaration
 * that is not plain, and on an fcoe. `args` are the eliminator's arguments
 * before the scrutinee: the parameters, motives, methods and indices.
 * `null` when the scrutinee is neither.
 */
export function elimFormal(g: Globals, sort: string, levels: readonly Level[], args: readonly Val[], scrutinee: Val): Val | null {
  const h = formal(g, scrutinee);
  if (h === null) return null;
  const ref = g.sort(sort) ?? internal(`no sort ${sort}`);
  const shared = args.slice(0, ref.data.params.length + ref.data.sorts.length + ref.data.cons.length);
  const motive = at(shared, ref.data.params.length + ref.sort);
  const elim = (indices: readonly Val[], x: Val): Val => eliminate(g, sort, levels, [...shared, ...indices, x]);
  if (h.tag === "HCom") {
    // E3: com r s (j. P δ̄ (hcom r j T b [tubes])) [φ ↦ j. elim (N j)] (elim b)
    const indices = args.slice(shared.length);
    const line: Line = { name: "j", at: (l) => applyAll(g, motive, [...indices, hcom(g, h.r, l, h.type, h.tubes, h.cap)]) };
    const tubes = h.tubes.map((t) => ({ cof: t.cof, name: t.name, body: (j: Val) => elim(indices, t.body(j)) }));
    return com(g, h.r, h.s, line, tubes, elim(indices, h.cap));
  }
  if (h.tag !== "FCoe") return null;
  // E4: coe r s (w. P δ̄(w) (fcoe r w L t)) (elim δ̄(r) t)
  const indicesAt = (z: Val): Val[] => (dataView(g, h.line.at(z)) ?? internal("an fcoe along no data type")).indices.slice();
  const line: Line = { name: "w", at: (z) => applyAll(g, motive, [...indicesAt(z), fcoe(g, h.r, z, h.line, h.arg)]) };
  return coe(g, h.r, h.s, line, elim(indicesAt(h.r), h.arg));
}

