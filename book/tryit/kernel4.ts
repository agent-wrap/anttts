// The kernel of chapters 11 to 13: chapter 10's kernel, and the
// interval, faces, extension types, coe and hcom. Each new part names
// the chapter that explains it.

import {
  type Term, type Binder, type Level, type Face,
  lvl, lv, lsuc, lmax, lsubst, levelEq, wholeLevel, show, refuse,
  v, bvar, app, Pi, Pis, Lam, Type, data, con, elim, spine, rebuild, mapVars,
} from "./terms4.ts";

// Every check that can be switched off, for chapter 16. Leave them on.
export const rules = {
  checkArg: true, eta: true, ownName: true, positivity: true, universe: true,
  cover: true, boundary: true, cap: true,
};

// ---------------------------------------------------------------------
// Values
// ---------------------------------------------------------------------

export type Val =
  | { tag: "type"; level: Level }
  | { tag: "pi"; name: string; dom: Val; cod: Clo }
  | { tag: "lam"; name: string; body: Clo }
  | { tag: "recty"; fields: { name: string; type: Term }[]; env: Env }
  | { tag: "rec"; fields: { name: string; value: Val }[] }
  | { tag: "data"; name: string; levels: Level[]; args: Val[] }
  | { tag: "con"; sort: string; con: string; args: Val[] }
  | { tag: "elim"; sort: string; levels: Level[]; args: Val[] }
  | { tag: "neu"; head: Head; spine: Frame[] }
  | CubeVal;

// Chapter 11 on. A dimension is { tag: "end" } or a variable of 𝕀.
export type CubeVal =
  | { tag: "I" }
  | { tag: "end"; end: 0 | 1 }
  | { tag: "dlam"; name: string; body: Clo }
  | { tag: "split"; faces: FaceV[] } // a split no face of which holds yet
  | { tag: "ext"; names: string[]; type: Term; faces: Face[]; env: Env } // like a record type: terms and their env
  | { tag: "plam"; names: string[]; body: (dims: Val[]) => Val };

// A variable carries its type, so that a stuck e @ r can find the
// boundary of e (chapter 12). Stuck coe and hcom are heads too (chapter 13).
export type Head =
  | { tag: "var"; lvl: number; type: Val | null }
  | { tag: "axiom"; name: string; levels: Level[] }
  | { tag: "coe"; r: Val; s: Val; line: Line; term: Val }
  | { tag: "hcom"; r: Val; s: Val; type: Val; tubes: TubeV[]; cap: Val };

export type Frame =
  | { tag: "app"; arg: Val }
  | { tag: "proj"; field: string }
  | { tag: "elim"; sort: string; levels: Level[]; args: Val[] }
  | { tag: "papp"; dims: Val[] };

export type Env = { vals: Val[]; levels: Record<string, Level> };

// A closure: a term and its environment, or a TypeScript function.
export type Clo = { env: Env; body: Term } | { fn: (x: Val) => Val };

// A line is a value for each dimension: the z. A of coe (chapter 13).
export type Line = (z: Val) => Val;

// A face as a value: its cofibration, and its body, computed only when asked.
export type FaceV = { cof: Cof; body: () => Val };

export type TubeV = { cof: Cof; body: Line };

export const extend = (env: Env, x: Val): Env => ({ vals: [x, ...env.vals], levels: env.levels });

export const variable = (level: number, type: Val | null = null): Val => ({ tag: "neu", head: { tag: "var", lvl: level, type }, spine: [] });

export const I: Val = { tag: "I" };

export const lam = (name: string, fn: (x: Val) => Val): Val => ({ tag: "lam", name, body: { fn } });

// ---------------------------------------------------------------------
// Fuel (chapter 6)
// ---------------------------------------------------------------------

export const fuel = { budget: 20000, left: 20000 };
function tick(): void {
  if (--fuel.left < 0) refuse(`out of fuel after ${fuel.budget} steps`);
}

// ---------------------------------------------------------------------
// Dimensions and cofibrations (chapter 11)
// ---------------------------------------------------------------------

export type Cof =
  | { tag: "eq"; r: Val; s: Val }
  | { tag: "and" | "or"; a: Cof; b: Cof }
  | { tag: "top" }
  | { tag: "bot" };

const lvlOf = (r: Val): number => (r.tag === "neu" && r.head.tag === "var" ? r.head.lvl : -1);

export function sameDim(r: Val, s: Val): boolean {
  if (r.tag === "end" || s.tag === "end") return r.tag === "end" && s.tag === "end" && r.end === s.end;
  return lvlOf(r) === lvlOf(s);
}

// The context's equations between dimensions, as a union-find: each
// variable that was equated to something points at it.
export type Eqs = Map<number, Val>;

export function find(eqs: Eqs, r: Val): Val {
  while (r.tag === "neu" && eqs.has(lvlOf(r))) r = eqs.get(lvlOf(r))!;
  return r;
}

// Add r = s. A variable points at 0 or 1, or at the older variable.
// null means the equations now say 0 = 1: no point satisfies them.
export function union(eqs: Eqs, r: Val, s: Val): Eqs | null {
  [r, s] = [find(eqs, r), find(eqs, s)];
  if (sameDim(r, s)) return eqs;
  if (r.tag === "end" && s.tag === "end") return null;
  const [from, to] = r.tag === "end" || (s.tag !== "end" && lvlOf(s) > lvlOf(r)) ? [s, r] : [r, s];
  return new Map(eqs).set(lvlOf(from), to);
}

// Does φ hold at the generic point: for every value of the free
// dimensions? The context's equations are already substituted.
export function holds(phi: Cof): boolean {
  switch (phi.tag) {
    case "top":
      return true;
    case "bot":
      return false;
    case "eq":
      return sameDim(phi.r, phi.s);
    case "and":
      return holds(phi.a) && holds(phi.b);
    case "or":
      return holds(phi.a) || holds(phi.b); // the disjunction property
  }
}

// φ as a disjunction of clauses; a clause is a list of equations.
export function clauses(phi: Cof): [Val, Val][][] {
  switch (phi.tag) {
    case "top":
      return [[]];
    case "bot":
      return [];
    case "eq":
      return [[[phi.r, phi.s]]];
    case "or":
      return [...clauses(phi.a), ...clauses(phi.b)];
    case "and":
      return clauses(phi.a).flatMap((x) => clauses(phi.b).map((y) => [...x, ...y]));
  }
}

const solve = (eqs: Eqs | null, clause: [Val, Val][]): Eqs | null =>
  clause.reduce<Eqs | null>((acc, [r, s]) => acc && union(acc, r, s), eqs);

// Can φ hold at all: does some clause not say 0 = 1?
export const possible = (phi: Cof): boolean => clauses(phi).some((cl) => solve(new Map(), cl) !== null);

export function evalCof(env: Env, t: Term): Cof {
  switch (t.tag) {
    case "top":
    case "bot":
      return { tag: t.tag };
    case "eq":
      return { tag: "eq", r: evaluate(env, t.r), s: evaluate(env, t.s) };
    case "and":
    case "or":
      return { tag: t.tag, a: evalCof(env, t.a), b: evalCof(env, t.b) };
    default:
      return refuse(`${show(t)} is not a cofibration`);
  }
}

// φ₁ ∧ … ∧ φₙ as a term; ⊤ when there is none.
const conj = (phis: Term[]): Term => phis.slice(1).reduce<Term>((a, b) => ({ tag: "and", a, b }), phis[0] ?? { tag: "top" });

const anyOf = (phis: Cof[]): Cof => phis.reduce<Cof>((a, b) => ({ tag: "or", a, b }), { tag: "bot" });

const mapCof = (phi: Cof, f: (r: Val) => Val): Cof =>
  phi.tag === "eq" ? { tag: "eq", r: f(phi.r), s: f(phi.s) }
  : phi.tag === "and" || phi.tag === "or" ? { tag: phi.tag, a: mapCof(phi.a, f), b: mapCof(phi.b, f) }
  : phi;

// A dimension that no context has, to look at a line at a point
// nothing is known about (chapter 13). It never ends up in a value.
let generics = 0;
const generic = (): Val => variable(-1 - generics++, I);

// ---------------------------------------------------------------------
// The environment of declarations
// ---------------------------------------------------------------------

export type Con = { name: string; fields: Binder[]; targets: Term[] };
export type DataDecl = {
  name: string;
  levels: string[];
  params: Binder[];
  indices: Binder[];
  level: Level;
  cons: Con[];
};
type DataEntry = { decl: DataDecl; former: Term; conTypes: Term[]; elimType: Term; iota: Term[] };
export type Decl =
  | { tag: "axiom"; levels: string[]; type: Term }
  | { tag: "def"; levels: string[]; type: Term; value: Term }
  | { tag: "data"; levels: string[]; entry: DataEntry | null };

export const env = new Map<string, Decl>();

const lookup = (name: string): Decl => env.get(name) ?? refuse(`${name} is not declared`);
function dataOf(name: string): DataEntry {
  const d = lookup(name);
  if (d.tag !== "data") return refuse(`${name} is not a data type`);
  return d.entry ?? refuse(`${name} is still being checked`);
}
const levelMap = (names: string[], levels: Level[]): Record<string, Level> =>
  Object.fromEntries(names.map((n, i) => [n, levels[i] ?? lvl(0)]));
const top0 = (names: string[], levels: Level[]): Env => ({ vals: [], levels: levelMap(names, levels) });

// ---------------------------------------------------------------------
// evaluate
// ---------------------------------------------------------------------

export function evaluate(env: Env, t: Term): Val {
  switch (t.tag) {
    case "var":
      return env.vals[t.idx] ?? refuse(`#${t.idx} is not in scope`);
    case "type":
      return { tag: "type", level: lsubst(t.level, env.levels) };
    case "const": {
      const d = lookup(t.name);
      const levels = t.levels.map((l) => lsubst(l, env.levels));
      if (d.tag === "def") {
        tick();
        return evaluate(top0(d.levels, levels), d.value);
      }
      if (d.tag === "axiom") return { tag: "neu", head: { tag: "axiom", name: t.name, levels }, spine: [] };
      return refuse(`${t.name} is declared data: write it with data()`);
    }
    case "pi":
      return { tag: "pi", name: t.name, dom: evaluate(env, t.dom), cod: { env, body: t.cod } };
    case "lam":
      return { tag: "lam", name: t.name, body: { env, body: t.body } };
    case "app":
      return apply(evaluate(env, t.fn), evaluate(env, t.arg));
    case "the":
      return evaluate(env, t.term);
    case "let":
      return evaluate(extend(env, evaluate(env, t.value)), t.body);
    case "recty":
      return { tag: "recty", fields: t.fields, env };
    case "rec":
      return { tag: "rec", fields: t.fields.map((f) => ({ name: f.name, value: evaluate(env, f.value) })) };
    case "proj":
      return project(evaluate(env, t.term), t.field);
    case "data":
      return { tag: "data", name: t.name, levels: t.levels.map((l) => lsubst(l, env.levels)), args: [] };
    case "con":
      return { tag: "con", sort: t.sort, con: t.con, args: t.args.map((a) => evaluate(env, a)) };
    case "elim":
      return { tag: "elim", sort: t.sort, levels: t.levels.map((l) => lsubst(l, env.levels)), args: [] };
    case "free":
      return refuse(`${t.name} is a free name`);
    case "I":
      return I;
    case "end":
      return { tag: "end", end: t.end };
    case "dlam":
      return { tag: "dlam", name: t.name, body: { env, body: t.body } };
    case "eq":
    case "and":
    case "or":
    case "top":
    case "bot":
      return refuse(`the cofibration ${show(t)} is not a value`);
    case "split":
      return splitV(t.faces.map((f) => ({ cof: evalCof(env, f.cof), body: () => evaluate(env, f.body) })));
    case "ext":
      return { tag: "ext", names: t.names, type: t.type, faces: t.faces, env };
    case "plam":
      return { tag: "plam", names: t.names, body: (dims) => evaluate(dims.reduce(extend, env), t.body) };
    case "papp":
      return pappV(evaluate(env, t.fn), t.dims.map((r) => evaluate(env, r)));
    case "coe":
      return coeV(evaluate(env, t.r), evaluate(env, t.s), (z) => evaluate(extend(env, z), t.line), evaluate(env, t.term));
    case "hcom": {
      const tubes = t.tubes.map((u) => ({ cof: evalCof(env, u.cof), body: (z: Val) => evaluate(extend(env, z), u.body) }));
      return hcomV(evaluate(env, t.r), evaluate(env, t.s), evaluate(env, t.type), tubes, evaluate(env, t.cap));
    }
  }
}

export const inst = (clo: Clo, x: Val): Val => ("fn" in clo ? clo.fn(x) : evaluate(extend(clo.env, x), clo.body));

export function apply(f: Val, a: Val): Val {
  switch (f.tag) {
    case "lam":
    case "dlam":
      tick();
      return inst(f.body, a);
    case "neu":
      return { ...f, spine: [...f.spine, { tag: "app", arg: a }] };
    case "data":
      return { ...f, args: [...f.args, a] };
    case "elim": {
      const args = [...f.args, a];
      return args.length < elimArity(f.sort) ? { ...f, args } : iota(f.sort, f.levels, args);
    }
    default:
      return refuse(`a ${f.tag} cannot be applied`);
  }
}

export function project(r: Val, field: string): Val {
  if (r.tag === "rec") return r.fields.find((f) => f.name === field)?.value ?? refuse(`no field ${field}`);
  if (r.tag === "neu") return { ...r, spine: [...r.spine, { tag: "proj", field }] };
  return refuse(`a ${r.tag} has no fields`);
}

// A split computes to the first face that holds (chapter 11). A split
// that was checked always has one; this kernel keeps the rest stuck.
function splitV(faces: FaceV[]): Val {
  const hit = faces.find((f) => holds(f.cof));
  return hit !== undefined ? hit.body() : { tag: "split", faces: faces.filter((f) => possible(f.cof)) };
}

// ---------------------------------------------------------------------
// Extension types and paths (chapter 12)
// ---------------------------------------------------------------------

type ExtV = Extract<Val, { tag: "ext" }>;

// An extension type at the dimensions r̄: the type A(r̄), and the faces.
// A face's body is computed only when someone asks for it.
export function openExt(e: ExtV, dims: Val[]): { type: Val; faces: FaceV[] } {
  const env = dims.reduce(extend, e.env);
  return { type: evaluate(env, e.type), faces: e.faces.map((f) => ({ cof: evalCof(env, f.cof), body: () => evaluate(env, f.body) })) };
}

// e @ r̄. On ⟨ī⟩ t it is t at r̄. On a stuck e, a face of e's TYPE
// may hold at r̄: then that face is the answer.
export function pappV(e: Val, dims: Val[]): Val {
  if (e.tag === "plam") return e.body(dims);
  if (e.tag !== "neu") return refuse(`a ${e.tag} cannot be applied to a dimension`);
  const type = typeOfNeu(e);
  if (type?.tag === "ext") {
    const face = openExt(type, dims).faces.find((f) => holds(f.cof));
    if (face !== undefined) return face.body();
  }
  return { ...e, spine: [...e.spine, { tag: "papp", dims }] };
}

// The type of a stuck value: its head's type, carried along its spine.
export function typeOfNeu(n: Extract<Val, { tag: "neu" }>): Val | null {
  const h = n.head;
  let type: Val | null =
    h.tag === "var" ? h.type
    : h.tag === "coe" ? h.line(h.s)
    : h.tag === "hcom" ? h.type
    : axiomType(h.name, h.levels);
  for (let i = 0; i < n.spine.length && type !== null; i++) {
    type = frameType(type, { tag: "neu", head: h, spine: n.spine.slice(0, i) }, n.spine[i]!);
  }
  return type;
}

function axiomType(name: string, levels: Level[]): Val | null {
  const d = lookup(name);
  return d.tag === "axiom" ? evaluate(top0(d.levels, levels), d.type) : null;
}

function frameType(type: Val, here: Val, f: Frame): Val | null {
  switch (f.tag) {
    case "app":
      return type.tag === "pi" ? inst(type.cod, f.arg) : null;
    case "proj":
      return type.tag === "recty" ? fieldType(type, here, f.field) : null;
    case "papp":
      return type.tag === "ext" ? openExt(type, f.dims).type : null;
    case "elim": {
      const e = dataOf(f.sort);
      let et = evaluate(top0(elimLevels(e.decl), f.levels), e.elimType);
      for (const a of f.args) et = open(et, a);
      return open(et, here);
    }
  }
}

// ---------------------------------------------------------------------
// coe and hcom (chapter 13)
// ---------------------------------------------------------------------

const asPi = (x: Val): Extract<Val, { tag: "pi" }> => (x.tag === "pi" ? x : refuse(`expected a function type, got a ${x.tag}`));
const asRec = (x: Val): Extract<Val, { tag: "recty" }> => (x.tag === "recty" ? x : refuse(`expected a record type, got a ${x.tag}`));
const asExt = (x: Val): ExtV => (x.tag === "ext" ? x : refuse(`expected an extension type, got a ${x.tag}`));
const plam = (names: string[], body: (dims: Val[]) => Val): Val => ({ tag: "plam", names, body });

// coe r s (z. A) t: move t from A(r) to A(s). The rule depends on the
// type former of A, looked at for a z nothing is known about.
export function coeV(r: Val, s: Val, line: Line, t: Val): Val {
  if (sameDim(r, s)) return t; // coe r r is the identity (H5)
  const A = line(generic());
  if (A.tag === "type") return t; // HT.1
  if (A.tag === "pi") return coePi(r, s, line, t);
  if (A.tag === "recty") return coeRec(r, s, line, t);
  if (A.tag === "ext") return coeExt(r, s, line, t);
  if (A.tag === "data" && closed(A.name)) return t; // a data type with no parameters and no indices
  return { tag: "neu", head: { tag: "coe", r, s, line, term: t }, spine: [] };
}

// HΠ.1: coe r s (z. (x : A z) → B z x) f
//   = λ x′. coe r s (z. B z (coe s z (z. A z) x′)) (f (coe s r (z. A z) x′))
function coePi(r: Val, s: Val, line: Line, f: Val): Val {
  const dom: Line = (z) => asPi(line(z)).dom;
  return lam(asPi(line(s)).name, (x) =>
    coeV(r, s, (z) => inst(asPi(line(z)).cod, coeV(s, z, dom, x)), apply(f, coeV(s, r, dom, x))),
  );
}

// HR.1: field by field. A later field's type is taken at the earlier
// fields as they move, from r to z.
function coeRec(r: Val, s: Val, line: Line, t: Val): Val {
  const fields = asRec(line(generic())).fields;
  const moved: Line[] = [];
  fields.forEach((f, k) => {
    const type: Line = (z) => {
      const rt = asRec(line(z));
      return evaluate(moved.slice(0, k).reduce((e, m) => extend(e, m(z)), rt.env), rt.fields[k]!.type);
    };
    moved.push((z) => coeV(r, z, type, project(t, f.name)));
  });
  return { tag: "rec", fields: fields.map((f, k) => ({ name: f.name, value: moved[k]!(s) })) };
}

// HE.1: ⟨ī⟩ com r s (z. A z ī) [φ ī ↦ z. u z ī] (e @ ī), and a plain
// coe when no face can hold at all (HE.1b).
function coeExt(r: Val, s: Val, line: Line, e: Val): Val {
  const shape = asExt(line(generic()));
  const none = openExt(shape, shape.names.map(generic)).faces.every((f) => !possible(f.cof));
  return plam(shape.names, (dims) => {
    const A: Line = (z) => openExt(asExt(line(z)), dims).type;
    if (none) return coeV(r, s, A, pappV(e, dims));
    const tubes = openExt(asExt(line(r)), dims).faces.map((f, h) => ({
      cof: f.cof,
      body: (z: Val) => openExt(asExt(line(z)), dims).faces[h]!.body(),
    }));
    return comV(r, s, A, tubes, pappV(e, dims));
  });
}

// hcom r s A [φ ↦ z. u] b: a box with a cap b at r and tubes u, closed
// at s. It is the cap when r = s, and the tube where a face holds (H5).
export function hcomV(r: Val, s: Val, A: Val, tubes: TubeV[], cap: Val): Val {
  if (sameDim(r, s)) return cap;
  const live = tubes.filter((u) => possible(u.cof)); // a dead tube is never looked at
  const hit = live.find((u) => holds(u.cof));
  if (hit !== undefined) return hit.body(s);
  if (A.tag === "pi") {
    // HΠ.2: point by point.
    return lam(A.name, (x) => hcomV(r, s, inst(A.cod, x), live.map((u) => ({ cof: u.cof, body: (z: Val) => apply(u.body(z), x) })), apply(cap, x)));
  }
  if (A.tag === "recty") return hcomRec(r, s, A, live, cap);
  if (A.tag === "ext") {
    // HE.2: the boundary of the type becomes more tubes.
    return plam(A.names, (dims) => {
      const o = openExt(A, dims);
      const own = o.faces.map((f) => ({ cof: f.cof, body: () => f.body() }));
      return hcomV(r, s, o.type, [...own, ...live.map((u) => ({ cof: u.cof, body: (z: Val) => pappV(u.body(z), dims) }))], pappV(cap, dims));
    });
  }
  return { tag: "neu", head: { tag: "hcom", r, s, type: A, tubes: live, cap }, spine: [] };
}

// HR.2: the first field by hcom, every later field by com, along its
// type at the earlier fields as they are filled from r to z.
function hcomRec(r: Val, s: Val, A: Extract<Val, { tag: "recty" }>, tubes: TubeV[], cap: Val): Val {
  const filled: Line[] = [];
  A.fields.forEach((f, k) => {
    const type: Line = (z) => evaluate(filled.slice(0, k).reduce((e, m) => extend(e, m(z)), A.env), f.type);
    const own = tubes.map((u) => ({ cof: u.cof, body: (z: Val) => project(u.body(z), f.name) }));
    const b = project(cap, f.name);
    filled.push(k === 0 ? (z) => hcomV(r, z, type(r), own, b) : (z) => comV(r, z, type, own, b));
  });
  return { tag: "rec", fields: A.fields.map((f, k) => ({ name: f.name, value: filled[k]!(s) })) };
}

// H3: com is not a primitive. It is hcom after coe:
// com r s (z. A) [φ ↦ z. u] b = hcom r s A(s) [φ ↦ z. coe z s (z. A) u] (coe r s (z. A) b)
export function comV(r: Val, s: Val, line: Line, tubes: TubeV[], b: Val): Val {
  const moved = tubes.map((u) => ({ cof: u.cof, body: (z: Val) => coeV(z, s, line, u.body(z)) }));
  return hcomV(r, s, line(s), moved, coeV(r, s, line, b));
}

function closed(name: string): boolean {
  const d = dataOf(name).decl;
  return d.params.length === 0 && d.indices.length === 0;
}

// ---------------------------------------------------------------------
// quote: a value back to a term
// ---------------------------------------------------------------------

export function quote(depth: number, x: Val): Term {
  switch (x.tag) {
    case "type":
      return { tag: "type", level: x.level };
    case "pi":
      return { tag: "pi", name: x.name, dom: quote(depth, x.dom), cod: quote(depth + 1, inst(x.cod, variable(depth, x.dom))) };
    case "lam":
      return { tag: "lam", name: x.name, body: quote(depth + 1, inst(x.body, variable(depth))) };
    case "recty": {
      let e = x.env;
      return {
        tag: "recty",
        fields: x.fields.map((f, k) => {
          const type = evaluate(e, f.type);
          e = extend(e, variable(depth + k, type));
          return { name: f.name, type: quote(depth + k, type) };
        }),
      };
    }
    case "rec":
      return { tag: "rec", fields: x.fields.map((f) => ({ name: f.name, value: quote(depth, f.value) })) };
    case "data":
      return app(data(x.name, ...x.levels), ...x.args.map((a) => quote(depth, a)));
    case "con":
      return con(x.sort, x.con, ...x.args.map((a) => quote(depth, a)));
    case "elim":
      return app(elim(x.sort, ...x.levels), ...x.args.map((a) => quote(depth, a)));
    case "I":
      return { tag: "I" };
    case "end":
      return { tag: "end", end: x.end };
    case "dlam":
      return { tag: "dlam", name: x.name, body: quote(depth + 1, inst(x.body, variable(depth, I))) };
    case "split":
      return { tag: "split", faces: x.faces.map((f) => ({ cof: quoteCof(depth, f.cof), body: quote(depth, f.body()) })) };
    case "plam": {
      const n = x.names.length;
      return { tag: "plam", names: x.names, body: quote(depth + n, x.body(x.names.map((_, k) => variable(depth + k, I)))) };
    }
    case "ext":
      return quoteExt(depth, x);
    case "neu":
      return quoteNeu(depth, x);
  }
}

// Each face of an extension type is read back under its own clauses,
// so its body is computed only where the face holds.
function quoteExt(depth: number, x: ExtV): Term {
  const n = x.names.length;
  const dims = x.names.map((_, k) => variable(depth + k, I));
  const faces: Face[] = [];
  x.faces.forEach((_, h) => {
    for (const clause of clauses(openExt(x, dims).faces[h]!.cof)) {
      const eqs = solve(new Map(), clause);
      if (eqs === null) continue;
      const here = openExt(x, dims.map((d) => find(eqs, d)));
      const cof = clause.map(([r, s]): Term => ({ tag: "eq", r: quote(depth + n, r), s: quote(depth + n, s) }));
      faces.push({
        cof: conj(cof),
        body: quote(depth + n, here.faces[h]!.body()),
      });
    }
  });
  return { tag: "ext", names: x.names, type: quote(depth + n, openExt(x, dims).type), faces };
}

function quoteCof(depth: number, phi: Cof): Term {
  switch (phi.tag) {
    case "eq":
      return { tag: "eq", r: quote(depth, phi.r), s: quote(depth, phi.s) };
    case "and":
    case "or":
      return { tag: phi.tag, a: quoteCof(depth, phi.a), b: quoteCof(depth, phi.b) };
    default:
      return { tag: phi.tag };
  }
}

function quoteNeu(depth: number, x: Extract<Val, { tag: "neu" }>): Term {
  const h = x.head;
  const q = (y: Val): Term => quote(depth, y);
  const z = variable(depth, I);
  let t: Term;
  if (h.tag === "var") {
    if (h.lvl < 0) return refuse("a generic dimension escaped into a value");
    t = bvar(depth - 1 - h.lvl);
  } else if (h.tag === "axiom") t = { tag: "const", name: h.name, levels: h.levels };
  else if (h.tag === "coe") t = { tag: "coe", r: q(h.r), s: q(h.s), name: "z", line: quote(depth + 1, h.line(z)), term: q(h.term) };
  else {
    const tubes = h.tubes.map((u) => ({ cof: quoteCof(depth, u.cof), name: "z", body: quote(depth + 1, u.body(z)) }));
    t = { tag: "hcom", r: q(h.r), s: q(h.s), type: q(h.type), tubes, cap: q(h.cap) };
  }
  for (const f of x.spine) {
    if (f.tag === "app") t = app(t, q(f.arg));
    else if (f.tag === "proj") t = { tag: "proj", term: t, field: f.field };
    else if (f.tag === "papp") t = { tag: "papp", fn: t, dims: f.dims.map(q) };
    else t = app(elim(f.sort, ...f.levels), ...f.args.map(q), t);
  }
  return t;
}

// ---------------------------------------------------------------------
// Contexts (chapter 11): variables, dimensions, and one clause
// ---------------------------------------------------------------------

// The equations in eqs are already substituted: env holds, for each
// dimension variable, the dimension it is now equal to.
export type Ctx = { names: string[]; types: Val[]; env: Env; params: string[]; eqs: Eqs };

export const emptyCtx = (params: string[] = []): Ctx => ({ names: [], types: [], env: { vals: [], levels: {} }, params, eqs: new Map() });

export function bind(ctx: Ctx, name: string, type: Val): [Ctx, Val] {
  const x = variable(ctx.names.length, type);
  return [define(ctx, name, type, x), x];
}
const define = (ctx: Ctx, name: string, type: Val, value: Val): Ctx => ({
  ...ctx,
  names: [name, ...ctx.names],
  types: [type, ...ctx.types],
  env: extend(ctx.env, value),
});

export const showV = (ctx: Ctx, x: Val): string => show(quote(ctx.names.length, x), ctx.names);

// Assume φ. Each clause that can hold gives one context, with its
// equations solved and substituted everywhere. No clause: nothing to do.
export function under(ctx: Ctx, phi: Cof): Ctx[] {
  const out: Ctx[] = [];
  for (const clause of clauses(phi)) {
    const eqs = solve(ctx.eqs, clause);
    if (eqs !== null) out.push(eqs === ctx.eqs ? ctx : substitute(ctx, eqs));
  }
  return out;
}

// The context again, with the new equations put in: each type is read
// back and evaluated anew, so whatever was stuck on a dimension can move.
function substitute(old: Ctx, eqs: Eqs): Ctx {
  let ctx: Ctx = { ...emptyCtx(old.params), eqs };
  const n = old.names.length;
  for (let k = 0; k < n; k++) {
    const [name, type, value] = [old.names[n - 1 - k]!, old.types[n - 1 - k]!, old.env.vals[n - 1 - k]!];
    if (type.tag === "I") {
      ctx = define(ctx, name, I, find(eqs, variable(k, I)));
      continue;
    }
    const t = evaluate(ctx.env, quote(k, type));
    const own = value.tag === "neu" && value.head.tag === "var" && value.head.lvl === k && value.spine.length === 0;
    ctx = define(ctx, name, t, own ? variable(k, t) : evaluate(ctx.env, quote(k, value)));
  }
  return ctx;
}

// A value of the context `from`, moved into a context made from it by under().
export const restrict = (from: Ctx, to: Ctx, x: Val): Val => (from === to ? x : evaluate(to.env, quote(from.names.length, x)));

// The dimensions bound last, outermost first.
const lastDims = (ctx: Ctx, n: number): Val[] => ctx.env.vals.slice(0, n).reverse();

// ---------------------------------------------------------------------
// The walk before typing (chapter 11): every place has a class
// ---------------------------------------------------------------------

type Place = "term" | "dimension" | "cofibration";

// Text must be a raw term of the class its place asks for, even where
// it is never typed. `scope` gives each variable's class, #0 first.
export function walk(t: Term, want: Place = "term", scope: Place[] = []): void {
  const ill = (what: string): never => refuse(`IllSorted: ${what} stands where a ${want} goes`);
  const go = (u: Term, w: Place = "term", s: Place[] = scope): void => walk(u, w, s);
  const dims = (n: number): Place[] => [...Array<Place>(n).fill("dimension"), ...scope];
  if (t.tag === "var") {
    const cls = scope[t.idx] ?? "term";
    return cls === want ? undefined : ill(`the ${cls} variable #${t.idx}`);
  }
  if (t.tag === "end") return want === "dimension" ? undefined : ill(`the dimension ${t.end}`);
  if (t.tag === "eq" || t.tag === "and" || t.tag === "or" || t.tag === "top" || t.tag === "bot") {
    if (want !== "cofibration") ill(`the cofibration ${show(t)}`);
    if (t.tag === "eq") [t.r, t.s].forEach((r) => go(r, "dimension"));
    if (t.tag === "and" || t.tag === "or") [t.a, t.b].forEach((p) => go(p, "cofibration"));
    return;
  }
  if (want !== "term") ill(`a term`);
  switch (t.tag) {
    case "I":
      return ill("𝕀");
    case "pi":
      if (t.dom.tag === "I") return go(t.cod, "term", dims(1));
      go(t.dom);
      return go(t.cod, "term", ["term", ...scope]);
    case "lam":
      return go(t.body, "term", ["term", ...scope]);
    case "dlam":
      return go(t.body, "term", dims(1));
    case "app": {
      go(t.fn);
      const a = t.arg;
      // An argument may be of any class: f r applies a function on 𝕀.
      const isDim = a.tag === "end" || (a.tag === "var" && scope[a.idx] === "dimension");
      return isDim ? undefined : go(a);
    }
    case "the":
      return [t.type, t.term].forEach((u) => go(u));
    case "let":
      go(t.type);
      go(t.value);
      return go(t.body, "term", ["term", ...scope]);
    case "recty":
      return t.fields.forEach((f, k) => go(f.type, "term", [...Array<Place>(k).fill("term"), ...scope]));
    case "rec":
      return t.fields.forEach((f) => go(f.value));
    case "proj":
      return go(t.term);
    case "con":
      return t.args.forEach((a) => go(a));
    case "split":
      return t.faces.forEach((f) => (go(f.cof, "cofibration"), go(f.body)));
    case "ext":
      go(t.type, "term", dims(t.names.length));
      return t.faces.forEach((f) => (go(f.cof, "cofibration", dims(t.names.length)), go(f.body, "term", dims(t.names.length))));
    case "plam":
      return go(t.body, "term", dims(t.names.length));
    case "papp":
      go(t.fn);
      return t.dims.forEach((r) => go(r, "dimension"));
    case "coe":
      [t.r, t.s].forEach((r) => go(r, "dimension"));
      go(t.line, "term", dims(1));
      return go(t.term);
    case "hcom":
      [t.r, t.s].forEach((r) => go(r, "dimension"));
      go(t.type);
      t.tubes.forEach((u) => (go(u.cof, "cofibration"), go(u.body, "term", dims(1))));
      return go(t.cap);
    default:
      return;
  }
}

// ---------------------------------------------------------------------
// infer and check
// ---------------------------------------------------------------------

function inScope(ctx: Ctx, l: Level): void {
  wholeLevel(l);
  for (const name of Object.keys(l.vars)) {
    if (!ctx.params.includes(name)) refuse(`level ${name} is not a parameter here`);
  }
}

function levelsOf(ctx: Ctx, name: string, levels: Level[], want: number): void {
  if (levels.length !== want) refuse(`${name} takes ${want} level(s), got ${levels.length}`);
  levels.forEach((l) => inScope(ctx, l));
}

export function checkDim(ctx: Ctx, r: Term): void {
  if (r.tag === "end") return;
  if (r.tag === "var" && ctx.types[r.idx]?.tag === "I") return;
  refuse(`ExpectedDimension: ${show(r, ctx.names)} is not a dimension`);
}

export function checkCof(ctx: Ctx, phi: Term): void {
  if (phi.tag === "eq") return [phi.r, phi.s].forEach((r) => checkDim(ctx, r));
  if (phi.tag === "and" || phi.tag === "or") return [phi.a, phi.b].forEach((p) => checkCof(ctx, p));
  if (phi.tag !== "top" && phi.tag !== "bot") refuse(`ExpectedCofibration: ${show(phi, ctx.names)} is not a cofibration`);
}

const showCof = (ctx: Ctx, phi: Cof): string => show(quoteCof(ctx.names.length, phi), ctx.names);

const disagree = (phi: string, psi: string): never => refuse(`BoundaryMismatch: the faces ${phi} and ${psi} disagree where both hold`);

// Is t a type, and at which level? Or is it a pretype: a form that has
// no level and is no element of any universe (chapter 11)?
export function isType(ctx: Ctx, t: Term): Level | "pretype" {
  switch (t.tag) {
    case "I":
      return refuse("𝕀 is not a type: it stands only as the domain of a Π");
    case "pi": {
      const dom = t.dom.tag === "I" ? "pretype" : isType(ctx, t.dom);
      const [inner] = bind(ctx, t.name, t.dom.tag === "I" ? I : evaluate(ctx.env, t.dom));
      const cod = isType(inner, t.cod);
      return dom === "pretype" || cod === "pretype" ? "pretype" : lmax(dom, cod);
    }
    case "ext":
      return isExt(ctx, t);
    default: {
      const ty = infer(ctx, t);
      return ty.tag === "type" ? ty.level : refuse(`${show(t, ctx.names)} is not a type`);
    }
  }
}

// A type, not a pretype: what a field, a data type, coe and hcom need.
export function asType(ctx: Ctx, t: Term): Level {
  const l = isType(ctx, t);
  return l !== "pretype" ? l : refuse(`NotKan: ${show(t, ctx.names)} is a pretype, not a type`);
}

// Ext (ī). A [φ ↦ u | …] (chapter 12, P4.f).
function isExt(ctx: Ctx, t: Extract<Term, { tag: "ext" }>): Level {
  const n = t.names.length;
  let inner = ctx;
  for (const name of t.names) [inner] = bind(inner, name, I);
  const level = asType(inner, t.type);
  const A = evaluate(inner.env, t.type);
  t.faces.forEach((f, h) => {
    checkCof(inner, f.cof);
    let outside = false;
    mapVars(f.cof, (x, d) => ((outside ||= x.tag === "var" && x.idx - d >= n), x));
    if (outside) refuse(`ExtBoundaryScope: the face ${show(f.cof, inner.names)} mentions a dimension that Ext does not bind`);
    const phi = evalCof(inner.env, f.cof);
    if (!possible(phi)) refuse(`ExtBoundaryScope: the face ${show(f.cof, inner.names)} can never hold`);
    for (const c of under(inner, phi)) check(c, f.body, restrict(inner, c, A));
    for (const g of t.faces.slice(0, h)) {
      const both: Cof = { tag: "and", a: evalCof(inner.env, g.cof), b: phi };
      for (const c of under(inner, both)) {
        if (!conv(c, restrict(inner, c, A), evaluate(c.env, f.body), evaluate(c.env, g.body))) {
          disagree(show(g.cof, inner.names), show(f.cof, inner.names));
        }
      }
    }
  });
  return level;
}

export function infer(ctx: Ctx, t: Term): Val {
  switch (t.tag) {
    case "var": {
      const type = ctx.types[t.idx] ?? refuse(`#${t.idx} is not in scope`);
      return type.tag === "I" ? refuse(`IllSorted: ${ctx.names[t.idx]} is a dimension, not a term`) : type;
    }
    case "type":
      inScope(ctx, t.level);
      return { tag: "type", level: lsuc(t.level) };
    case "const": {
      const d = lookup(t.name);
      levelsOf(ctx, t.name, t.levels, d.levels.length);
      if (d.tag === "data") return refuse(`${t.name} is declared data: write it with data()`);
      return evaluate(top0(d.levels, t.levels), d.type);
    }
    case "pi":
    case "ext": {
      const l = isType(ctx, t);
      return l !== "pretype" ? { tag: "type", level: l } : refuse(`${show(t, ctx.names)} is a pretype: it has no type`);
    }
    case "app": {
      const fnType = infer(ctx, t.fn);
      if (fnType.tag !== "pi") return refuse(`${show(t.fn, ctx.names)} is not a function`);
      if (fnType.dom.tag === "I") checkDim(ctx, t.arg);
      else if (rules.checkArg) check(ctx, t.arg, fnType.dom);
      return inst(fnType.cod, evaluate(ctx.env, t.arg));
    }
    case "the": {
      isType(ctx, t.type);
      const type = evaluate(ctx.env, t.type);
      check(ctx, t.term, type);
      return type;
    }
    case "let": {
      isType(ctx, t.type);
      const type = evaluate(ctx.env, t.type);
      check(ctx, t.value, type);
      return infer(define(ctx, t.name, type, evaluate(ctx.env, t.value)), t.body);
    }
    case "recty": {
      let level = lvl(0);
      let inner = ctx;
      for (const f of t.fields) {
        level = lmax(level, asType(inner, f.type));
        [inner] = bind(inner, f.name, evaluate(inner.env, f.type));
      }
      return { tag: "type", level };
    }
    case "proj": {
      const rt = infer(ctx, t.term);
      if (rt.tag !== "recty") return refuse(`${show(t.term, ctx.names)} is not a record`);
      return fieldType(rt, evaluate(ctx.env, t.term), t.field);
    }
    case "data": {
      const d = lookup(t.name);
      levelsOf(ctx, t.name, t.levels, d.levels.length);
      if (d.tag !== "data") return refuse(`${t.name} is not a data type`);
      const former = d.entry?.former ?? pending.get(t.name) ?? refuse(`${t.name} is not ready`);
      return evaluate(top0(d.levels, t.levels), former);
    }
    case "elim": {
      const e = dataOf(t.sort);
      levelsOf(ctx, `elim ${t.sort}`, t.levels, e.decl.levels.length + 1);
      return evaluate(top0(elimLevels(e.decl), t.levels), e.elimType);
    }
    case "papp": {
      // P4.e: e @ r̄ has type A(r̄).
      const et = infer(ctx, t.fn);
      if (et.tag !== "ext") return refuse(`ExpectedPath: ${show(t.fn, ctx.names)} is not a path`);
      if (et.names.length !== t.dims.length) refuse(`${show(t.fn, ctx.names)} takes ${et.names.length} dimension(s)`);
      t.dims.forEach((r) => checkDim(ctx, r));
      return openExt(et, t.dims.map((r) => evaluate(ctx.env, r))).type;
    }
    case "coe": {
      // H2: t : A(r) gives coe r s (z. A) t : A(s).
      [t.r, t.s].forEach((r) => checkDim(ctx, r));
      asType(bind(ctx, t.name, I)[0], t.line);
      const at = (r: Term): Val => evaluate(extend(ctx.env, evaluate(ctx.env, r)), t.line);
      check(ctx, t.term, at(t.r));
      return at(t.s);
    }
    case "hcom":
      return inferHcom(ctx, t);
    case "free":
      return refuse(`${t.name} is a free name`);
    case "I":
    case "end":
    case "eq":
    case "and":
    case "or":
    case "top":
    case "bot":
      return refuse(`IllSorted: ${show(t, ctx.names)} is not a term`);
    default:
      return refuse(`cannot infer a type for ${show(t, ctx.names)}; wrap it in the`);
  }
}

// H1: hcom r s A [φₖ ↦ z. uₖ] b : A, when each tube starts at the cap
// and two tubes agree where both faces hold. No face needs to hold (H6).
function inferHcom(ctx: Ctx, t: Extract<Term, { tag: "hcom" }>): Val {
  [t.r, t.s].forEach((r) => checkDim(ctx, r));
  asType(ctx, t.type);
  const A = evaluate(ctx.env, t.type);
  check(ctx, t.cap, A);
  const cap = evaluate(ctx.env, t.cap);
  const r = evaluate(ctx.env, t.r);
  t.tubes.forEach((u, k) => {
    checkCof(ctx, u.cof);
    const phi = evalCof(ctx.env, u.cof);
    for (const c of under(ctx, phi)) {
      const Ac = restrict(ctx, c, A);
      check(bind(c, u.name, I)[0], u.body, Ac);
      const start = evaluate(extend(c.env, restrict(ctx, c, r)), u.body);
      if (rules.cap && !conv(c, Ac, start, restrict(ctx, c, cap))) {
        refuse(`BoundaryMismatch: the tube ${show(u.cof, ctx.names)} starts at ${showV(c, start)}, not at the cap ${showV(c, restrict(ctx, c, cap))}`);
      }
    }
    for (const w of t.tubes.slice(0, k)) {
      for (const c of under(ctx, { tag: "and", a: evalCof(ctx.env, w.cof), b: phi })) {
        const [inner, z] = bind(c, "z", I);
        const [a, b] = [evaluate(extend(c.env, z), u.body), evaluate(extend(c.env, z), w.body)];
        if (!conv(inner, restrict(ctx, c, A), a, b)) refuse(`BoundaryMismatch: the tubes ${show(w.cof, ctx.names)} and ${show(u.cof, ctx.names)} disagree`);
      }
    }
  });
  return A;
}

export function fieldType(rt: Extract<Val, { tag: "recty" }>, r: Val, name: string): Val {
  let e = rt.env;
  for (const f of rt.fields) {
    if (f.name === name) return evaluate(e, f.type);
    e = extend(e, project(r, f.name));
  }
  return refuse(`the record has no field ${name}`);
}

export function check(ctx: Ctx, t: Term, type: Val): void {
  switch (t.tag) {
    case "lam": {
      if (type.tag !== "pi") return refuse(`a λ cannot have type ${showV(ctx, type)}`);
      if (type.dom.tag === "I") return refuse(`a function on 𝕀 is written λ𝕀, not λ`);
      const [inner, x] = bind(ctx, t.name, type.dom);
      return check(inner, t.body, inst(type.cod, x));
    }
    case "dlam": {
      if (type.tag !== "pi" || type.dom.tag !== "I") return refuse(`a λ𝕀 cannot have type ${showV(ctx, type)}`);
      const [inner, i] = bind(ctx, t.name, I);
      return check(inner, t.body, inst(type.cod, i));
    }
    case "rec": {
      if (type.tag !== "recty") return refuse(`a record cannot have type ${showV(ctx, type)}`);
      const want = type.fields.map((f) => f.name).join(", ");
      if (t.fields.map((f) => f.name).join(", ") !== want) refuse(`the record needs the fields ${want}`);
      let e = type.env;
      t.fields.forEach((f, k) => {
        check(ctx, f.value, evaluate(e, type.fields[k]!.type));
        e = extend(e, evaluate(ctx.env, f.value));
      });
      return;
    }
    case "con":
      return checkCon(ctx, t, type);
    case "let": {
      isType(ctx, t.type);
      const ty = evaluate(ctx.env, t.type);
      check(ctx, t.value, ty);
      return check(define(ctx, t.name, ty, evaluate(ctx.env, t.value)), t.body, type);
    }
    case "split":
      return checkSplit(ctx, t.faces, type);
    case "plam":
      return checkPlam(ctx, t, type);
    default: {
      const actual = infer(ctx, t);
      if (!convType(ctx, actual, type)) refuse(`${show(t, ctx.names)} has type ${showV(ctx, actual)}, not ${showV(ctx, type)}`);
    }
  }
}

// [φ₁ ↦ t₁ | …] (chapter 11, L2): the faces cover, each body is checked
// under its face, and two bodies agree where both faces hold.
function checkSplit(ctx: Ctx, faces: Face[], type: Val): void {
  faces.forEach((f) => checkCof(ctx, f.cof));
  const phis = faces.map((f) => evalCof(ctx.env, f.cof));
  if (rules.cover && !holds(anyOf(phis))) {
    refuse(`CofibrationNotEntailed: the faces ${faces.map((f) => show(f.cof, ctx.names)).join(", ")} do not cover`);
  }
  faces.forEach((f, k) => {
    for (const c of under(ctx, phis[k]!)) check(c, f.body, restrict(ctx, c, type));
    for (let l = 0; l < k; l++) {
      for (const c of under(ctx, { tag: "and", a: phis[l]!, b: phis[k]! })) {
        if (!conv(c, restrict(ctx, c, type), evaluate(c.env, f.body), evaluate(c.env, faces[l]!.body))) {
          disagree(showCof(ctx, phis[l]!), showCof(ctx, phis[k]!));
        }
      }
    }
  });
}

// ⟨ī⟩ t : Ext (ī). A [φ ↦ u] (chapter 12, P4.i): t : A, and t is u
// wherever a face holds.
function checkPlam(ctx: Ctx, t: Extract<Term, { tag: "plam" }>, type: Val): void {
  if (type.tag !== "ext") return refuse(`ExpectedPath: ⟨${t.names.join(" ")}⟩ … cannot have type ${showV(ctx, type)}`);
  const n = t.names.length;
  if (type.names.length !== n) return refuse(`⟨${t.names.join(" ")}⟩ binds ${n} dimension(s), the type ${type.names.length}`);
  let inner = ctx;
  for (const name of t.names) [inner] = bind(inner, name, I);
  const o = openExt(type, lastDims(inner, n));
  check(inner, t.body, o.type);
  o.faces.forEach((f, h) => {
    for (const c of under(inner, f.cof)) {
      const here = openExt(type, lastDims(c, n));
      const [got, want] = [evaluate(c.env, t.body), here.faces[h]!.body()];
      if (rules.boundary && !conv(c, here.type, got, want)) {
        refuse(`BoundaryMismatch: where ${showCof(inner, f.cof)}, the body is ${showV(c, got)}, and the type says ${showV(c, want)}`);
      }
    }
  });
}

function checkCon(ctx: Ctx, t: Extract<Term, { tag: "con" }>, type: Val): void {
  if (type.tag !== "data" || type.name !== t.sort) return refuse(`${t.con} cannot have type ${showV(ctx, type)}`);
  const e = dataOf(t.sort);
  const k = e.decl.cons.findIndex((c) => c.name === t.con);
  if (k < 0) return refuse(`${t.sort} has no constructor ${t.con}`);
  const fields = e.decl.cons[k]!.fields.length;
  if (t.args.length !== fields) return refuse(`${t.con} takes ${fields} field(s), got ${t.args.length}`);
  let tel = evaluate(top0(e.decl.levels, type.levels), e.conTypes[k]!);
  for (const p of type.args.slice(0, e.decl.params.length)) tel = open(tel, p);
  for (const a of t.args) {
    if (tel.tag !== "pi") return refuse("bad constructor type");
    check(ctx, a, tel.dom);
    tel = inst(tel.cod, evaluate(ctx.env, a));
  }
  if (!convType(ctx, tel, type)) refuse(`${t.con} builds ${showV(ctx, tel)}, not ${showV(ctx, type)}`);
}

const open = (tel: Val, x: Val): Val => (tel.tag === "pi" ? inst(tel.cod, x) : refuse("bad telescope"));

// ---------------------------------------------------------------------
// The judge
// ---------------------------------------------------------------------

export function conv(ctx: Ctx, type: Val, a: Val, b: Val): boolean {
  if (type.tag === "I") return sameDim(a, b);
  if (type.tag === "pi") {
    if (!rules.eta && (a.tag === "lam") !== (b.tag === "lam")) return false;
    const [inner, x] = bind(ctx, type.name, type.dom);
    return conv(inner, inst(type.cod, x), apply(a, x), apply(b, x));
  }
  if (type.tag === "ext") {
    // P4.η: two paths are equal when they are equal at fresh dimensions.
    let inner = ctx;
    for (const name of type.names) [inner] = bind(inner, name, I);
    const dims = lastDims(inner, type.names.length);
    return conv(inner, openExt(type, dims).type, pappV(a, dims), pappV(b, dims));
  }
  if (type.tag === "recty") {
    if (!rules.eta && (a.tag === "rec") !== (b.tag === "rec")) return false;
    return type.fields.every((f) => conv(ctx, fieldType(type, a, f.name), project(a, f.name), project(b, f.name)));
  }
  if (type.tag === "type") return convType(ctx, a, b);
  if (a.tag === "con" && b.tag === "con" && type.tag === "data") {
    if (a.con !== b.con) return false;
    const e = dataOf(a.sort);
    const k = e.decl.cons.findIndex((c) => c.name === a.con);
    let tel = evaluate(top0(e.decl.levels, type.levels), e.conTypes[k]!);
    for (const p of type.args.slice(0, e.decl.params.length)) tel = open(tel, p);
    return a.args.every((x, i) => {
      if (tel.tag !== "pi" || !conv(ctx, tel.dom, x, b.args[i]!)) return false;
      tel = inst(tel.cod, x);
      return true;
    });
  }
  return a.tag === "neu" && b.tag === "neu" && convNeu(ctx, a, b);
}

export function convType(ctx: Ctx, a: Val, b: Val): boolean {
  if (a.tag === "type" && b.tag === "type") return levelEq(a.level, b.level);
  if (a.tag === "I" && b.tag === "I") return true;
  if (a.tag === "pi" && b.tag === "pi") {
    if (!convType(ctx, a.dom, b.dom)) return false;
    const [inner, x] = bind(ctx, a.name, a.dom);
    return convType(inner, inst(a.cod, x), inst(b.cod, x));
  }
  if (a.tag === "recty" && b.tag === "recty") {
    if (a.fields.map((f) => f.name).join() !== b.fields.map((f) => f.name).join()) return false;
    let [ea, eb, inner] = [a.env, b.env, ctx];
    return a.fields.every((f, k) => {
      const ta = evaluate(ea, f.type);
      if (!convType(inner, ta, evaluate(eb, b.fields[k]!.type))) return false;
      const [next, x] = bind(inner, f.name, ta);
      [ea, eb, inner] = [extend(ea, x), extend(eb, x), next];
      return true;
    });
  }
  if (a.tag === "ext" && b.tag === "ext") return convExt(ctx, a, b);
  if (a.tag === "data" && b.tag === "data") {
    if (a.name !== b.name || !a.levels.every((l, i) => levelEq(l, b.levels[i]!))) return false;
    const d = lookup(a.name);
    const former = (d.tag === "data" ? d.entry?.former : undefined) ?? pending.get(a.name)!;
    let tel = evaluate(top0(d.levels, a.levels), former);
    return a.args.every((x, i) => {
      if (tel.tag !== "pi" || !conv(ctx, tel.dom, x, b.args[i]!)) return false;
      tel = inst(tel.cod, x);
      return true;
    });
  }
  return a.tag === "neu" && b.tag === "neu" && convNeu(ctx, a, b);
}

// P4.q: two extension types are equal when their types are, their faces
// cover the same points, and the two boundaries agree there.
function convExt(ctx: Ctx, a: ExtV, b: ExtV): boolean {
  const n = a.names.length;
  if (b.names.length !== n) return false;
  let inner = ctx;
  for (const name of a.names) [inner] = bind(inner, name, I);
  const [oa, ob] = [openExt(a, lastDims(inner, n)), openExt(b, lastDims(inner, n))];
  if (!convType(inner, oa.type, ob.type)) return false;
  const [pa, pb] = [anyOf(oa.faces.map((f) => f.cof)), anyOf(ob.faces.map((f) => f.cof))];
  const within = (p: Cof, q: Cof): boolean => under(inner, p).every((c) => holds(mapCof(q, (r) => find(c.eqs, r))));
  if (!within(pa, pb) || !within(pb, pa)) return false;
  return under(inner, pa).every((c) => {
    const [ha, hb] = [openExt(a, lastDims(c, n)), openExt(b, lastDims(c, n))];
    const fa = ha.faces.find((f) => holds(f.cof))!;
    const fb = hb.faces.find((f) => holds(f.cof))!;
    return conv(c, ha.type, fa.body(), fb.body());
  });
}

// Two stuck values: equal heads, then equal frames, one by one.
function convNeu(ctx: Ctx, a: Extract<Val, { tag: "neu" }>, b: Extract<Val, { tag: "neu" }>): boolean {
  if (!convHead(ctx, a.head, b.head) || a.spine.length !== b.spine.length) return false;
  let type = typeOfNeu({ tag: "neu", head: a.head, spine: [] });
  for (let i = 0; i < a.spine.length; i++) {
    const [fa, fb] = [a.spine[i]!, b.spine[i]!];
    const here: Val = { tag: "neu", head: a.head, spine: a.spine.slice(0, i) };
    if (type === null) return false;
    if (fa.tag === "app" && fb.tag === "app") {
      if (type.tag !== "pi" || !conv(ctx, type.dom, fa.arg, fb.arg)) return false;
    } else if (fa.tag === "proj" && fb.tag === "proj") {
      if (fa.field !== fb.field) return false;
    } else if (fa.tag === "papp" && fb.tag === "papp") {
      if (!fa.dims.every((r, k) => sameDim(r, fb.dims[k]!))) return false;
    } else if (fa.tag === "elim" && fb.tag === "elim" && fa.sort === fb.sort) {
      const e = dataOf(fa.sort);
      let et = evaluate(top0(elimLevels(e.decl), fa.levels), e.elimType);
      for (let j = 0; j < fa.args.length; j++) {
        if (et.tag !== "pi" || !conv(ctx, et.dom, fa.args[j]!, fb.args[j]!)) return false;
        et = inst(et.cod, fa.args[j]!);
      }
    } else return false;
    type = frameType(type, here, fa);
  }
  return true;
}

function convHead(ctx: Ctx, a: Head, b: Head): boolean {
  if (a.tag === "var" && b.tag === "var") return a.lvl === b.lvl;
  if (a.tag === "axiom" && b.tag === "axiom") return a.name === b.name && a.levels.every((l, i) => levelEq(l, b.levels[i]!));
  if (a.tag === "coe" && b.tag === "coe") {
    if (!sameDim(a.r, b.r) || !sameDim(a.s, b.s)) return false;
    const [inner, z] = bind(ctx, "z", I);
    return convType(inner, a.line(z), b.line(z)) && conv(ctx, a.line(a.r), a.term, b.term);
  }
  if (a.tag === "hcom" && b.tag === "hcom") {
    if (!sameDim(a.r, b.r) || !sameDim(a.s, b.s) || !convType(ctx, a.type, b.type) || a.tubes.length !== b.tubes.length) return false;
    const tubes = a.tubes.every((u, k) => {
      const w = b.tubes[k]!;
      return under(ctx, u.cof).every((c) => {
        if (!holds(mapCof(w.cof, (r) => find(c.eqs, r)))) return false;
        const [inner, z] = bind(c, "z", I);
        const there = (body: Line): Val => evaluate(inner.env, quote(ctx.names.length + 1, body(z)));
        return conv(inner, restrict(ctx, c, a.type), there(u.body), there(w.body));
      });
    });
    return tubes && conv(ctx, a.type, a.cap, b.cap);
  }
  return false;
}

// ---------------------------------------------------------------------
// Data types and their eliminators (chapters 8 and 9)
// ---------------------------------------------------------------------

const pending = new Map<string, Term>();

const elimLevels = (d: DataDecl): string[] => [...d.levels, fresh("κ", new Set(d.levels))];
const elimArity = (sort: string): number => {
  const d = dataOf(sort).decl;
  return d.params.length + 1 + d.cons.length + d.indices.length + 1;
};

function fresh(base: string, taken: Set<string>): string {
  let name = base;
  while (taken.has(name)) name += "′";
  taken.add(name);
  return name;
}

function mentionsData(t: Term, name: string): boolean {
  let hit = false;
  rebuild(t, (u) => {
    if (u.tag === "data" && u.name === name) hit = true;
    return undefined;
  });
  return hit;
}

function positive(d: DataDecl, c: Con, [field, type]: Binder): void {
  let t = type;
  while (t.tag === "pi") {
    if (mentionsData(t.dom, d.name)) refuse(`${d.name} occurs left of an arrow in field ${field} of ${c.name}`);
    t = t.cod;
  }
  const [head, args] = spine(t);
  if (head.tag !== "data" || head.name !== d.name) refuse(`${d.name} occurs inside another type in field ${field} of ${c.name}`);
  const own = (x: Term, i: number): boolean => x.tag === "free" && x.name === d.params[i]?.[0];
  if (!args.slice(0, d.params.length).every(own)) refuse(`field ${field} of ${c.name} changes the parameters`);
  if (args.slice(d.params.length).some((u) => mentionsData(u, d.name))) refuse(`${d.name} occurs in an index of field ${field}`);
}

export function addData(d: DataDecl): void {
  fuel.left = fuel.budget;
  if (env.has(d.name)) refuse(`${d.name} is already declared`);
  const names = [...d.params, ...d.indices, ...d.cons.flatMap((c) => c.fields)].map(([n]) => n);
  const taken = new Set([...names, ...d.cons.map((c) => c.name)]);
  if (new Set([...d.params, ...d.indices].map(([n]) => n)).size !== d.params.length + d.indices.length) refuse("binder names must differ");
  for (const [n, t] of [...d.params, ...d.indices]) if (mentionsData(t, d.name)) refuse(`${n} cannot mention ${d.name}`);
  for (const c of d.cons) {
    for (const f of c.fields) if (rules.positivity && mentionsData(f[1], d.name)) positive(d, c, f);
    if (c.targets.length !== d.indices.length) refuse(`${c.name} needs ${d.indices.length} index target(s)`);
  }

  const own = d.levels.map((l) => lv(l));
  const D = (...args: Term[]): Term => app(data(d.name, ...own), ...args);
  const P = d.params.map(([n]) => v(n));
  const former = Pis([...d.params, ...d.indices], Type(d.level));
  const conTypes = d.cons.map((c) => Pis([...d.params, ...c.fields], D(...P, ...c.targets)));

  env.set(d.name, { tag: "data", levels: d.levels, entry: null });
  pending.set(d.name, former);
  try {
    asType(emptyCtx(d.levels), former);
    for (const [k, c] of d.cons.entries()) {
      let ctx = emptyCtx(d.levels);
      let t = conTypes[k]!;
      for (let i = 0; t.tag === "pi"; i++, t = t.cod) {
        const l = asType(ctx, t.dom);
        if (i >= d.params.length && rules.universe && !levelEq(lmax(l, d.level), d.level)) {
          refuse(`field ${t.name} of ${c.name} lives in Type ${show({ tag: "type", level: l }).slice(5)}, above ${show(Type(d.level))}`);
        }
        [ctx] = bind(ctx, t.name, evaluate(ctx.env, t.dom));
      }
      asType(ctx, t);
    }
  } catch (err) {
    env.delete(d.name);
    throw err;
  } finally {
    pending.delete(d.name);
  }

  const [kappa] = elimLevels(d).slice(-1) as [string];
  const M = fresh("M", taken);
  const x = fresh("x", taken);
  const rec = (c: Con): Binder[] => c.fields.filter(([, t]) => mentionsData(t, d.name));
  const methods = d.cons.map((c) => fresh(`m_${c.name}`, taken));
  const ihName = new Map(d.cons.flatMap((c) => rec(c).map(([f]) => [`${c.name}.${f}`, fresh(`ih_${f}`, taken)] as const)));
  const motive = Pis(d.indices, Pi(x, D(...P, ...d.indices.map(([n]) => v(n))), Type(lv(kappa))));
  const conOf = (c: Con): Term => con(d.name, c.name, ...c.fields.map(([n]) => v(n)));
  const methodType = (c: Con): Term =>
    Pis(
      [...c.fields, ...rec(c).map(([f, t]): Binder => [ihName.get(`${c.name}.${f}`)!, ihType(t, M, f, d.params.length)])],
      app(v(M), ...c.targets, conOf(c)),
    );
  const Ix = d.indices.map(([n]) => v(n));
  const elimType = Pis(
    [...d.params, [M, motive], ...d.cons.map((c, k): Binder => [methods[k]!, methodType(c)]), ...d.indices, [x, D(...P, ...Ix)]],
    app(v(M), ...Ix, v(x)),
  );
  const E = app(elim(d.name, ...own, lv(kappa)), ...P, v(M), ...methods.map(v));
  const iotas = d.cons.map((c, k) =>
    Lam(
      [...d.params.map(([n]) => n), M, ...methods, ...c.fields.map(([n]) => n)].join(" "),
      app(v(methods[k]!), ...c.fields.map(([n]) => v(n)), ...rec(c).map(([f, t]) => ihValue(t, E, f, d.params.length))),
    ),
  );

  env.set(d.name, { tag: "data", levels: d.levels, entry: { decl: d, former, conTypes, elimType, iota: iotas } });
}

function ihType(t: Term, M: string, f: string, params: number, depth = 0): Term {
  if (t.tag === "pi") return { ...t, cod: ihType(t.cod, M, f, params, depth + 1) };
  const ys = Array.from({ length: depth }, (_, i) => bvar(depth - 1 - i));
  return app(v(M), ...spine(t)[1].slice(params), app(v(f), ...ys));
}

function ihValue(t: Term, E: Term, f: string, params: number, depth = 0): Term {
  if (t.tag === "pi") return { tag: "lam", name: t.name, body: ihValue(t.cod, E, f, params, depth + 1) };
  const ys = Array.from({ length: depth }, (_, i) => bvar(depth - 1 - i));
  return app(E, ...spine(t)[1].slice(params), app(v(f), ...ys));
}

function iota(sort: string, levels: Level[], args: Val[]): Val {
  const target = args[args.length - 1]!;
  if (target.tag === "neu") {
    return { ...target, spine: [...target.spine, { tag: "elim", sort, levels, args: args.slice(0, -1) }] };
  }
  if (target.tag !== "con") return refuse(`elim ${sort} applied to a ${target.tag}`);
  tick();
  const e = dataOf(sort);
  const k = e.decl.cons.findIndex((c) => c.name === target.con);
  const rule = evaluate(top0(elimLevels(e.decl), levels), e.iota[k]!);
  const before = args.slice(0, e.decl.params.length + 1 + e.decl.cons.length);
  return [...before, ...target.args].reduce(apply, rule);
}

// ---------------------------------------------------------------------
// Doors
// ---------------------------------------------------------------------

export function addAxiom(name: string, type: Term, levels: string[] = []): void {
  fuel.left = fuel.budget;
  if (env.has(name)) refuse(`${name} is already declared`);
  walk(type);
  isType(emptyCtx(levels), type);
  env.set(name, { tag: "axiom", levels, type });
}

export function addDef(name: string, type: Term, value: Term, levels: string[] = []): void {
  fuel.left = fuel.budget;
  if (env.has(name)) refuse(`${name} is already declared`);
  walk(type);
  walk(value);
  const ctx = emptyCtx(levels);
  isType(ctx, type);
  if (!rules.ownName) env.set(name, { tag: "axiom", levels, type });
  try {
    check(ctx, value, evaluate(ctx.env, type));
  } catch (err) {
    env.delete(name);
    throw err;
  }
  env.set(name, { tag: "def", levels, type, value });
}

export function typeOf(t: Term, levels: string[] = []): Term {
  fuel.left = fuel.budget;
  walk(t);
  return quote(0, infer(emptyCtx(levels), t));
}

// Type ℓ, or "pretype" (chapter 11).
export function sortOf(t: Term): Term | string {
  fuel.left = fuel.budget;
  walk(t);
  const l = isType(emptyCtx(), t);
  return l === "pretype" ? "a pretype" : Type(l);
}

// Check a closed term, then run it to its normal form.
export function normalize(t: Term): Term {
  fuel.left = fuel.budget;
  walk(t);
  const type = infer(emptyCtx(), t);
  return quoteAt(0, type, evaluate({ vals: [], levels: {} }, t));
}

// Read a value back at its type. Under a λ, the variable gets its type,
// so that a path applied to it can find its ends.
function quoteAt(depth: number, type: Val, x: Val): Term {
  if (type.tag === "pi" && (x.tag === "lam" || x.tag === "dlam")) {
    const y = variable(depth, type.dom);
    return { tag: x.tag, name: x.name, body: quoteAt(depth + 1, inst(type.cod, y), apply(x, y)) };
  }
  return quote(depth, x);
}

export function equal(type: Term, a: Term, b: Term): boolean {
  fuel.left = fuel.budget;
  [type, a, b].forEach((t) => walk(t));
  const ctx = emptyCtx();
  isType(ctx, type);
  const ty = evaluate(ctx.env, type);
  check(ctx, a, ty);
  check(ctx, b, ty);
  return conv(ctx, ty, evaluate(ctx.env, a), evaluate(ctx.env, b));
}

// Free dimensions ī and a hypothesis φ over them: the context, and the
// terms with the names ī bound.
function withDims(dims: string, phi: Term, terms: Term[], place: Place = "term"): [Ctx, Cof, Term[], string[]] {
  fuel.left = fuel.budget;
  const names = dims.split(" ");
  const bound = [phi, ...terms].map((u) => names.reduce(abstractName, u));
  const scope = names.map((): Place => "dimension");
  walk(bound[0]!, "cofibration", scope);
  bound.slice(1).forEach((u) => walk(u, place, scope));
  let ctx = emptyCtx();
  for (const n of names) [ctx] = bind(ctx, n, I);
  checkCof(ctx, bound[0]!);
  return [ctx, evalCof(ctx.env, bound[0]!), bound.slice(1), names];
}

// Does ψ hold wherever the hypothesis φ does: in each of its clauses?
export function entails(dims: string, phi: Term, psi: Term): boolean {
  const [ctx, hyp, [goal]] = withDims(dims, phi, [psi], "cofibration");
  checkCof(ctx, goal!);
  return under(ctx, hyp).every((c) => holds(evalCof(c.env, goal!)));
}

// Check t : A under the hypothesis φ, once per clause. Returns what t
// computes to in each clause.
export function assuming(dims: string, phi: Term, type: Term, t: Term): Term {
  const [ctx, hyp, [typeT, tT], names] = withDims(dims, phi, [type, t]);
  isType(ctx, typeT!);
  const A = evaluate(ctx.env, typeT!);
  const out = under(ctx, hyp).map((c): Face => {
    check(c, tT!, restrict(ctx, c, A));
    const eqs = names.flatMap((_, k): Term[] => {
      const r = find(c.eqs, variable(k, I));
      return sameDim(r, variable(k, I)) ? [] : [{ tag: "eq", r: bvar(names.length - 1 - k), s: quote(names.length, r) }];
    });
    return { cof: conj(eqs), body: quote(names.length, evaluate(c.env, tT!)) };
  });
  return named({ tag: "split", faces: out }, names);
}

const abstractName = (t: Term, name: string): Term =>
  mapVars(t, (x, d) => (x.tag === "free" ? (x.name === name ? bvar(d) : x) : x.idx >= d ? bvar(x.idx + 1) : x));

// Put the names back for the free dimensions, to print a result.
const named = (t: Term, names: string[]): Term =>
  mapVars(t, (x, d) => (x.tag === "var" && x.idx >= d ? v(names[names.length - 1 - (x.idx - d)] ?? `#${x.idx}`) : x));
