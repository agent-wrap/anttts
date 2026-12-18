/**
 * The types that a declaration derives (signatures.md; theory-data.md N1 to
 * N4): the type formers of its sorts, the types of its constructors' fields,
 * the eliminator's type, and the fields of a record type. They are built
 * directly as values, with closures of the kernel's own, so no term is
 * written for them.
 */

import { at, internal } from "./error.ts";
import { levelInst, type Level } from "./level.ts";
import {
  apply,
  applyAll,
  dataType,
  delay,
  evaluate,
  extApp,
  extFamily,
  inst,
  later,
  pathCon,
  proj,
  whnf,
} from "./eval.ts";
import type { ConDecl, DataItem, FieldDecl, Globals, Tele } from "./globals.ts";
import { coe, com, fcoe, hcom, kanHeadType } from "./kan.ts";
import { spine, type Term } from "./term.ts";
import { INTERVAL, TERM, fn, type Frame, type Head, type Line, type Scope, type Val } from "./value.ts";

/**
 * Π over a telescope of terms: entry k is evaluated with `env` and the
 * earlier entries' variables, and `rest` builds what stands under them all.
 */
export function pis(
  g: Globals,
  levels: readonly Level[] | null,
  env: readonly Val[],
  tele: Tele,
  rest: (env: readonly Val[], vars: readonly Val[]) => Val,
): Val {
  const go = (k: number, env2: readonly Val[], vars: readonly Val[]): Val => {
    const entry = tele[k];
    if (entry === undefined) return rest(env2, vars);
    return {
      tag: "Pi",
      name: entry.name,
      dom: evaluate(g, { env: env2, levels }, entry.type),
      cod: fn((x) => go(k + 1, [...env2, x], [...vars, x])),
    };
  };
  return go(0, env, []);
}

/** X_σ : Π (p̄ : Γ_P) (ī : Δ_σ). Type ℓ. */
export function dataFormerType(g: Globals, data: DataItem, sort: number, levels: readonly Level[] | null): Val {
  return pis(g, levels, [], data.params, (ps) =>
    pis(g, levels, ps, at(data.sorts, sort).indices, () => ({
      tag: "Type",
      level: levelInst(data.universe, levels),
    })),
  );
}

/** R : Π (p̄ : Γ_P). Type ℓ. */
export function recordFormerType(g: Globals, name: string, levels: readonly Level[] | null): Val {
  const r = g.record(name) ?? internal(`no record ${name}`);
  return pis(g, levels, [], r.params, () => ({ tag: "Type", level: levelInst(r.universe, levels) }));
}

/** The type of a recursive field, (ȳ : Ψ) → X_τ p̄ ē′, with `env` the parameters and the external fields. */
function recFieldType(
  g: Globals,
  data: DataItem,
  levels: readonly Level[] | null,
  field: FieldDecl & { tag: "rec" },
  env: readonly Val[],
): Val {
  const params = env.slice(0, data.params.length);
  return pis(g, levels, env, field.doms, (env2) =>
    dataType(
      at(data.sorts, field.sort).name,
      levels ?? internal("a recursive field's type needs level arguments"),
      [...params, ...field.indices.map((t) => evaluate(g, { env: env2, levels }, t))],
    ),
  );
}

/** The external fields among the first `k` field values. */
function externals(con: ConDecl, values: readonly Val[], k: number): Val[] {
  return values.slice(0, k).filter((_, j) => at(con.fields, j).tag === "ext");
}

/** The type of field k of a constructor at parameters `params`, given the values of the earlier fields. */
export function conFieldType(
  g: Globals,
  data: DataItem,
  levels: readonly Level[],
  con: ConDecl,
  params: readonly Val[],
  values: readonly Val[],
  k: number,
): Val {
  const field = at(con.fields, k);
  const env = [...params, ...externals(con, values, k)];
  if (field.tag === "ext") return evaluate(g, { env, levels }, field.type);
  return recFieldType(g, data, levels, field, env);
}

/** The index terms of a constructor's target, at its parameters and fields. */
export function conIndices(
  g: Globals,
  levels: readonly Level[] | null,
  con: ConDecl,
  params: readonly Val[],
  values: readonly Val[],
): Val[] {
  const env = [...params, ...externals(con, values, con.fields.length)];
  return con.indices.map((t) => evaluate(g, { env, levels }, t));
}

/** c{ℓ̄} : Π (p̄ : Γ_P) (x̄ : fields) (ī : 𝕀). X_σ p̄ ē, the type of a path constructor's constant (hits.md). */
export function pathConType(g: Globals, data: DataItem, con: ConDecl, levels: readonly Level[]): Val {
  const sortName = at(data.sorts, con.sort).name;
  return pis(g, levels, [], data.params, (ps) => {
    const dims = (k: number, values: readonly Val[]): Val => {
      const name = con.dims[k];
      if (name === undefined) return dataType(sortName, levels, [...ps, ...conIndices(g, levels, con, ps, values)]);
      return { tag: "Pi", name, dom: INTERVAL, cod: fn(() => dims(k + 1, values)) };
    };
    const fields = (k: number, values: readonly Val[]): Val => {
      const field = con.fields[k];
      if (field === undefined) return dims(0, values);
      return {
        tag: "Pi",
        name: field.name,
        dom: conFieldType(g, data, levels, con, ps, values, k),
        cod: fn((x) => fields(k + 1, [...values, x])),
      };
    };
    return fields(0, []);
  });
}

/**
 * elim_X{ℓ̄, κ} : Π (p̄ : Γ_P) (P̄ : motives) (m̄ : methods) (ī : Δ_X) (x : X p̄ ī). P_X ī x
 * (eliminators.md; theory-data.md N4). The levels are the declaration's, then κ.
 */
export function elimType(g: Globals, sortName: string, levels: readonly Level[]): Val {
  const { data, sort } = g.sort(sortName) ?? internal(`no sort ${sortName}`);
  const decl = levels.slice(0, -1);
  const kappa = at(levels, levels.length - 1);
  const target = at(data.sorts, sort);
  return pis(g, decl, [], data.params, (ps) => {
    const motives = (k: number, Ps: readonly Val[]): Val => {
      const s = data.sorts[k];
      if (s === undefined) return methods(0, Ps);
      const ty = pis(g, decl, ps, s.indices, (_, idx) => ({
        tag: "Pi",
        name: "x",
        dom: dataType(s.name, decl, [...ps, ...idx]),
        cod: fn(() => ({ tag: "Type", level: kappa })),
      }));
      return { tag: "Pi", name: `P_${s.name}`, dom: ty, cod: fn((P) => motives(k + 1, [...Ps, P])) };
    };
    const methods = (k: number, Ps: readonly Val[], ms: readonly Val[] = []): Val => {
      const con = data.cons[k];
      if (con === undefined) {
        return pis(g, decl, ps, target.indices, (_, idx) => ({
          tag: "Pi",
          name: "x",
          dom: dataType(target.name, decl, [...ps, ...idx]),
          cod: fn((x) => applyAll(g, at(Ps, sort), [...idx, x])),
        }));
      }
      return {
        tag: "Pi",
        name: `m_${con.name}`,
        dom: methodType(g, data, decl, con, ps, Ps, ms),
        cod: fn((m) => methods(k + 1, Ps, [...ms, m])),
      };
    };
    return motives(0, []);
  });
}

/**
 * The type of the method for a constructor: its fields, each recursive one
 * followed by its hypothesis. For a path constructor the method is then an
 * element of `Ext (ī). P ē (c p̄ x̄ ī) [ξ ↦ mᴰ | …]`: over the dimensions,
 * equal on each face to the face read dependently (eliminators.md). `ms`
 * are the methods of the earlier constructors, which that reading uses.
 */
function methodType(
  g: Globals,
  data: DataItem,
  levels: readonly Level[],
  con: ConDecl,
  ps: readonly Val[],
  Ps: readonly Val[],
  ms: readonly Val[],
): Val {
  const sortName = at(data.sorts, con.sort).name;
  const go = (k: number, values: readonly Val[], exts: readonly Val[], hyps: ReadonlyMap<number, Val>): Val => {
    const field = con.fields[k];
    const env = [...ps, ...exts];
    if (field === undefined) {
      const idx = con.indices.map((t) => evaluate(g, { env, levels }, t));
      const motive = at(Ps, con.sort);
      if (con.dims.length === 0) {
        return applyAll(g, motive, [...idx, { tag: "Con", sort: sortName, con: con.name, args: values }]);
      }
      const reading: Reading = { data, levels, ms, Ps, hyps };
      return {
        tag: "ExtTy",
        names: con.dims,
        family: (dims) => applyAll(g, motive, [...idx, pathCon(g, sortName, con, levels, ps, values, dims)]),
        faces: (dims) => {
          const faceEnv = [...ps, ...values, ...dims];
          return con.faces.map((f) => ({
            cof: evaluate(g, { env: faceEnv, levels }, f.cof),
            body: () => depRead(g, reading, f.body, faceEnv),
          }));
        },
      };
    }
    if (field.tag === "ext") {
      return {
        tag: "Pi",
        name: field.name,
        dom: evaluate(g, { env, levels }, field.type),
        cod: fn((x) => go(k + 1, [...values, x], [...exts, x], hyps)),
      };
    }
    const hyp = (x: Val): Val =>
      pis(g, levels, env, field.doms, (env2, ys) =>
        applyAll(g, at(Ps, field.sort), [
          ...field.indices.map((t) => evaluate(g, { env: env2, levels }, t)),
          applyAll(g, x, ys),
        ]),
      );
    return {
      tag: "Pi",
      name: field.name,
      dom: recFieldType(g, data, levels, field, env),
      cod: fn((x) => ({
        tag: "Pi",
        name: `ih_${field.name}`,
        dom: hyp(x),
        cod: fn((ih) => go(k + 1, [...values, x], exts, new Map([...hyps, [ps.length + k, ih]]))),
      })),
    };
  };
  return go(0, [], [], new Map());
}

/**
 * What the dependent reading of a face needs: the methods of the earlier
 * constructors, and the hypothesis of each recursive field, by its place in
 * the face's context (the parameters, then the fields).
 */
interface Reading {
  readonly data: DataItem;
  readonly levels: readonly Level[];
  readonly ms: readonly Val[];
  /** The motives, one for each sort. */
  readonly Ps: readonly Val[];
  readonly hyps: ReadonlyMap<number, Val>;
}

/**
 * mᴰ, the dependent reading of a boundary term m (eliminators.md; theory-data.md
 * 19): a recursive field x ā reads as its hypothesis xᴰ ā; an earlier point
 * constructor c′ ā as its method at ā, each recursive argument followed by
 * its own reading; an earlier path constructor c′ p̄ ā r̄ as that, then `@ r̄`;
 * λv. m as λv. mᴰ; a composite (B5) as com in the motive along its own
 * filler, and an fcoe (B6) as coe in the motive along its own filler. The
 * grammar check let no other form into a face.
 */
function depRead(g: Globals, r: Reading, t: Term, env: readonly Val[]): Val {
  if (t.tag === "Lam") return { tag: "Lam", name: t.name, sort: TERM, body: fn((x) => depRead(g, r, t.body, [...env, x])) };
  const { head, args } = spine(t);
  const scope = { env, levels: r.levels };
  const method = (sort: string, con: string, fields: readonly Term[]): Val => {
    const ref = g.con(sort, con) ?? internal(`no constructor ${sort}.${con}`);
    let out = at(r.ms, ref.index);
    ref.decl.fields.forEach((field, k) => {
      const a = at(fields, k);
      out = apply(g, out, delay(g, scope, a));
      if (field.tag === "rec") out = apply(g, out, later(g, () => depRead(g, r, a, env)));
    });
    return out;
  };
  switch (head.tag) {
    case "Var": {
      const hyp = r.hyps.get(env.length - 1 - head.index) ?? internal("a face's head variable is no recursive field");
      return applyAll(g, hyp, args.map((a) => delay(g, scope, a)));
    }
    case "Con":
      return method(head.sort, head.con, head.args);
    case "PCon": {
      const ref = g.con(head.sort, head.con) ?? internal(`no constructor ${head.sort}.${head.con}`);
      const np = r.data.params.length;
      const nf = ref.decl.fields.length;
      const dims = args.slice(np + nf).map((d) => evaluate(g, scope, d));
      return extApp(g, method(head.sort, head.con, args.slice(np, np + nf)), dims);
    }
    case "HCom": {
      // B5ᴰ: com r′ s′ (w. P_τ δ̄ (hcom r′ w (X p̄ δ̄) [tubes] m)) [ψ ↦ y. m′ᴰ] mᴰ
      const rr = evaluate(g, scope, head.r);
      const { motive, indices } = motiveAt(g, r, head.type, scope);
      const type = evaluate(g, scope, head.type);
      const tubes = head.tubes.map((u) => ({
        cof: evaluate(g, scope, u.cof),
        name: u.name,
        body: (y: Val) => evaluate(g, { env: [...env, y], levels: r.levels }, u.body),
      }));
      const cap = delay(g, scope, head.cap);
      const line: Line = { name: "w", at: (w) => applyAll(g, motive, [...indices, hcom(g, rr, w, type, tubes, cap)]) };
      const read = head.tubes.map((u, k) => ({ cof: at(tubes, k).cof, name: u.name, body: (y: Val) => depRead(g, r, u.body, [...env, y]) }));
      return com(g, rr, evaluate(g, scope, head.s), line, read, depRead(g, r, head.cap, env));
    }
    case "FCoe": {
      // B6ᴰ: coe r′ s′ (w. P_τ δ̄(w) (fcoe r′ w (z. X p̄ δ̄(z)) m)) mᴰ
      const rr = evaluate(g, scope, head.r);
      const at_ = (z: Val) => ({ env: [...env, z], levels: r.levels });
      const fibre: Line = { name: head.name, at: (z) => evaluate(g, at_(z), head.line) };
      const arg = delay(g, scope, head.arg);
      const line: Line = {
        name: "w",
        at: (w) => {
          const { motive, indices } = motiveAt(g, r, head.line, at_(w));
          return applyAll(g, motive, [...indices, fcoe(g, rr, w, fibre, arg)]);
        },
      };
      return coe(g, rr, evaluate(g, scope, head.s), line, depRead(g, r, head.arg, env));
    }
    default:
      return internal("a face outside the boundary grammar");
  }
}

/** The motive of the sort that a type term `X_τ p̄ δ̄` names, and its index terms δ̄ evaluated. */
function motiveAt(g: Globals, r: Reading, type: Term, scope: Scope): { motive: Val; indices: Val[] } {
  const { head, args } = spine(type);
  const sort = head.tag === "DataTy" ? r.data.sorts.findIndex((s) => s.name === head.sort) : -1;
  if (sort < 0) return internal("a composite in a face at no sort of its declaration");
  return { motive: at(r.Ps, sort), indices: args.slice(r.data.params.length).map((e) => evaluate(g, scope, e)) };
}

/** The fields of a record type: their names, and the type of field k given the earlier fields' values. */
export interface Fields {
  readonly names: readonly string[];
  type(k: number, earlier: readonly Val[]): Val;
}

/** The fields of a type in head form, or `null` if it is not a record type. */
export function recordFields(g: Globals, ty: Val): Fields | null {
  const w = whnf(g, ty);
  if (w.tag === "RecTy") {
    return {
      names: w.names,
      type: (k, earlier) =>
        evaluate(g, { env: [...w.scope.env, ...earlier.slice(0, k)], levels: w.scope.levels }, at(w.types, k)),
    };
  }
  if (w.tag === "Former" && w.kind === "record") {
    const r = g.record(w.name) ?? internal(`no record ${w.name}`);
    if (w.args.length !== r.params.length) return null;
    return {
      names: r.fields.map((f) => f.name),
      type: (k, earlier) =>
        evaluate(g, { env: [...w.args, ...earlier.slice(0, k)], levels: w.levels }, at(r.fields, k).type),
    };
  }
  return null;
}

/** A data type in head form at all its arguments: its declaration and sort, or `null`. */
export function dataView(g: Globals, ty: Val): { data: DataItem; sort: number; levels: readonly Level[]; params: readonly Val[]; indices: readonly Val[] } | null {
  const w = whnf(g, ty);
  if (w.tag !== "Former" || w.kind !== "data") return null;
  const ref = g.sort(w.name) ?? internal(`no sort ${w.name}`);
  const np = ref.data.params.length;
  if (w.args.length !== np + at(ref.data.sorts, ref.sort).indices.length) return null;
  return { ...ref, levels: w.levels, params: w.args.slice(0, np), indices: w.args.slice(np) };
}

/** E5: a declaration with no constructor and no index has at most one element at each sort. */
export function isEmptyDecl(data: DataItem): boolean {
  return data.cons.length === 0 && data.sorts.every((s) => s.indices.length === 0);
}


// ---------------------------------------------------------------- the type of a stuck term

/** The type of a neutral's head: a variable's own, a constant's declared type at its levels, a Kan operation's type. */
export function headType(g: Globals, h: Head): Val {
  if (h.tag === "Var") return h.type;
  if (h.tag !== "Const") return kanHeadType(g, h);
  const d = g.def(h.name) ?? internal(`no definition ${h.name}`);
  return evaluate(g, { env: [], levels: h.levels }, d.type);
}

/**
 * The type of `cur` with one more frame, given that `cur` has the type
 * `ty` (extension-types.md §12): a Π's codomain at the argument, a field's
 * type, the motive at the indices and the scrutinee, the family at the
 * dimensions, the base of a subtype. `null` when `ty` has not the shape.
 */
export function frameType(g: Globals, ty: Val, cur: Val, f: Frame): Val | null {
  switch (f.tag) {
    case "App": {
      const p = whnf(g, ty);
      return p.tag === "Pi" ? inst(g, p.cod, f.arg) : null;
    }
    case "Proj": {
      const fields = recordFields(g, ty);
      const i = fields === null ? -1 : fields.names.indexOf(f.field);
      if (fields === null || i < 0) return null;
      return fields.type(i, fields.names.slice(0, i).map((n) => proj(g, cur, n)));
    }
    case "Elim": {
      let t = elimType(g, f.sort, f.levels);
      for (const a of [...f.args, cur]) {
        const p = whnf(g, t);
        if (p.tag !== "Pi") return null;
        t = inst(g, p.cod, a);
      }
      return t;
    }
    case "ExtApp": {
      const e = f.ext ?? whnf(g, ty);
      return e.tag === "ExtTy" ? extFamily(g, e, f.dims) : null;
    }
    case "OutS": {
      const s = f.sub ?? whnf(g, ty);
      return s.tag === "SubTy" ? s.type : null;
    }
    case "VProj":
      return f.b;
    case "Cap":
      return f.type;
  }
}

/** The type of a neutral: its head's type carried through its frames; `null` when none is found. */
export function neutralType(g: Globals, n: Val & { tag: "Neu" }): Val | null {
  let ty = headType(g, n.head);
  for (let k = 0; k < n.spine.length; k++) {
    const cur: Val = { tag: "Neu", head: n.head, spine: n.spine.slice(0, k) };
    const next = frameType(g, ty, cur, at(n.spine, k));
    if (next === null) return null;
    ty = next;
  }
  return ty;
}
