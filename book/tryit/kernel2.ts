// The kernel, complete for chapters 6 to 10: evaluation, the judge,
// records, data types and their eliminators. Chapter 4's terms go in;
// values come out; nothing ever substitutes into a term.

import {
  type Term, type Binder, type Level,
  lvl, lv, lsuc, lmax, lsubst, levelEq, wholeLevel, show, refuse,
  v, bvar, app, Pi, Pis, Lam, Type, data, con, elim, spine, rebuild,
} from "./terms.ts";

// Every check that can be switched off, for chapter 16. Leave them on.
export const rules = { checkArg: true, eta: true, ownName: true, positivity: true, universe: true };

// ---------------------------------------------------------------------
// Values (chapter 6)
// ---------------------------------------------------------------------

export type Val =
  | { tag: "type"; level: Level }
  | { tag: "pi"; name: string; dom: Val; cod: Clo }
  | { tag: "lam"; name: string; body: Clo }
  | { tag: "recty"; fields: { name: string; type: Term }[]; env: Env }
  | { tag: "rec"; fields: { name: string; value: Val }[] }
  | { tag: "data"; name: string; levels: Level[]; args: Val[] } // waiting for its arguments
  | { tag: "con"; sort: string; con: string; args: Val[] }
  | { tag: "elim"; sort: string; levels: Level[]; args: Val[] } // waiting for its arguments
  | { tag: "neu"; head: Head; spine: Frame[] }; // stuck: a head nothing can compute

export type Head = { tag: "var"; lvl: number } | { tag: "axiom"; name: string; levels: Level[] };
export type Frame =
  | { tag: "app"; arg: Val }
  | { tag: "proj"; field: string }
  | { tag: "elim"; sort: string; levels: Level[]; args: Val[] }; // every argument but the target

// What a term is evaluated under: a value for each index (vals[0] is #0),
// and a level for each level parameter.
export type Env = { vals: Val[]; levels: Record<string, Level> };

// A closure: a term under one binder, and the environment it was written in.
export type Clo = { env: Env; body: Term };

export const extend = (env: Env, x: Val): Env => ({ vals: [x, ...env.vals], levels: env.levels });

// A variable as a value. Its number counts binders from the OUTSIDE (a
// de Bruijn level), so it never needs renumbering when more binders open.
export const variable = (level: number): Val => ({ tag: "neu", head: { tag: "var", lvl: level }, spine: [] });

// ---------------------------------------------------------------------
// Fuel: the checker runs programs, so it carries a limit (chapter 6)
// ---------------------------------------------------------------------

export const fuel = { budget: 20000, left: 20000 };
function tick(): void {
  if (--fuel.left < 0) refuse(`out of fuel after ${fuel.budget} steps`);
}

// ---------------------------------------------------------------------
// The environment of declarations
// ---------------------------------------------------------------------

export type Con = { name: string; fields: Binder[]; targets: Term[] };
export type DataDecl = {
  name: string;
  levels: string[]; // level parameters
  params: Binder[]; // the same in every constructor
  indices: Binder[]; // may differ per constructor
  level: Level; // the data type lives in Type level
  cons: Con[];
};
type DataEntry = { decl: DataDecl; former: Term; conTypes: Term[]; elimType: Term; iota: Term[] };
export type Decl =
  | { tag: "axiom"; levels: string[]; type: Term }
  | { tag: "def"; levels: string[]; type: Term; value: Term }
  | { tag: "data"; levels: string[]; entry: DataEntry | null }; // null while it is being checked

export const env = new Map<string, Decl>();

const lookup = (name: string): Decl => env.get(name) ?? refuse(`${name} is not declared`);
function dataOf(name: string): DataEntry {
  const d = lookup(name);
  if (d.tag !== "data") return refuse(`${name} is not a data type`);
  return d.entry ?? refuse(`${name} is still being checked`);
}
const levelMap = (names: string[], levels: Level[]): Record<string, Level> =>
  Object.fromEntries(names.map((n, i) => [n, levels[i] ?? lvl(0)]));

// ---------------------------------------------------------------------
// evaluate: a term and an environment in, a value out (chapter 6)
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
        return evaluate({ vals: [], levels: levelMap(d.levels, levels) }, d.value); // unfold it (chapter 7)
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
      return evaluate(extend(env, evaluate(env, t.value)), t.body); // zeta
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
  }
}

// Run a closure on an argument.
export const inst = (clo: Clo, x: Val): Val => evaluate(extend(clo.env, x), clo.body);

export function apply(f: Val, a: Val): Val {
  switch (f.tag) {
    case "lam":
      tick();
      return inst(f.body, a); // beta
    case "neu":
      return { ...f, spine: [...f.spine, { tag: "app", arg: a }] }; // stuck: remember the argument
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

// ---------------------------------------------------------------------
// quote: a value back to a term, to print it (chapter 6)
// ---------------------------------------------------------------------

export function quote(depth: number, x: Val): Term {
  const fresh = variable(depth);
  switch (x.tag) {
    case "type":
      return { tag: "type", level: x.level };
    case "pi":
      return { tag: "pi", name: x.name, dom: quote(depth, x.dom), cod: quote(depth + 1, inst(x.cod, fresh)) };
    case "lam":
      return { tag: "lam", name: x.name, body: quote(depth + 1, inst(x.body, fresh)) };
    case "recty": {
      let e = x.env;
      return {
        tag: "recty",
        fields: x.fields.map((f, k) => {
          const type = quote(depth + k, evaluate(e, f.type));
          e = extend(e, variable(depth + k));
          return { name: f.name, type };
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
    case "neu": {
      const h = x.head;
      let t: Term = h.tag === "var" ? bvar(depth - 1 - h.lvl) : { tag: "const", name: h.name, levels: h.levels };
      for (const f of x.spine) {
        if (f.tag === "app") t = app(t, quote(depth, f.arg));
        else if (f.tag === "proj") t = { tag: "proj", term: t, field: f.field };
        else t = app(elim(f.sort, ...f.levels), ...f.args.map((a) => quote(depth, a)), t);
      }
      return t;
    }
  }
}

// ---------------------------------------------------------------------
// Contexts: what is in scope while we check
// ---------------------------------------------------------------------

// names[i] and types[i] belong to #i. env holds a value for each: a fresh
// variable for a λ or Π binder, the value itself for a let.
export type Ctx = { names: string[]; types: Val[]; env: Env; params: string[] };

export const emptyCtx = (params: string[] = []): Ctx => ({ names: [], types: [], env: { vals: [], levels: {} }, params });

function bind(ctx: Ctx, name: string, type: Val): [Ctx, Val] {
  const x = variable(ctx.names.length);
  return [define(ctx, name, type, x), x];
}
const define = (ctx: Ctx, name: string, type: Val, value: Val): Ctx => ({
  names: [name, ...ctx.names],
  types: [type, ...ctx.types],
  env: extend(ctx.env, value),
  params: ctx.params,
});

export const showV = (ctx: Ctx, x: Val): string => show(quote(ctx.names.length, x), ctx.names);

// ---------------------------------------------------------------------
// infer and check (chapter 3's two directions, chapter 4's rules)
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

// A term is a type when its own type is Type ℓ. Returns ℓ.
export function isType(ctx: Ctx, t: Term): Level {
  const ty = infer(ctx, t);
  return ty.tag === "type" ? ty.level : refuse(`${show(t, ctx.names)} is not a type`);
}

export function infer(ctx: Ctx, t: Term): Val {
  switch (t.tag) {
    case "var":
      return ctx.types[t.idx] ?? refuse(`#${t.idx} is not in scope`);
    case "type":
      inScope(ctx, t.level);
      return { tag: "type", level: lsuc(t.level) };
    case "const": {
      const d = lookup(t.name);
      levelsOf(ctx, t.name, t.levels, d.levels.length);
      if (d.tag === "data") return refuse(`${t.name} is declared data: write it with data()`);
      return evaluate({ vals: [], levels: levelMap(d.levels, t.levels) }, d.type);
    }
    case "pi": {
      const l1 = isType(ctx, t.dom);
      const [inner] = bind(ctx, t.name, evaluate(ctx.env, t.dom));
      return { tag: "type", level: lmax(l1, isType(inner, t.cod)) };
    }
    case "app": {
      const fnType = infer(ctx, t.fn);
      if (fnType.tag !== "pi") return refuse(`${show(t.fn, ctx.names)} is not a function`);
      if (rules.checkArg) check(ctx, t.arg, fnType.dom);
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
        level = lmax(level, isType(inner, f.type));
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
      return evaluate({ vals: [], levels: levelMap(d.levels, t.levels) }, former);
    }
    case "elim": {
      const e = dataOf(t.sort);
      levelsOf(ctx, `elim ${t.sort}`, t.levels, e.decl.levels.length + 1);
      return evaluate({ vals: [], levels: levelMap(elimLevels(e.decl), t.levels) }, e.elimType);
    }
    case "lam":
    case "rec":
    case "con":
      return refuse(`cannot infer a type for ${show(t, ctx.names)}; wrap it in the`);
    case "free":
      return refuse(`${t.name} is a free name`);
  }
}

// The type of field `name` of the record r, whose type is rt. A field's
// type may mention the fields before it, so those are projected out of r.
export function fieldType(rt: Extract<Val, { tag: "recty" }>, r: Val, name: string): Val {
  let e = rt.env;
  for (const f of rt.fields) {
    if (f.name === name) return evaluate(e, f.type);
    e = extend(e, project(r, f.name));
  }
  return refuse(`the record has no field ${name}`);
}

export function check(ctx: Ctx, t: Term, type: Val): void {
  if (t.tag === "lam") {
    if (type.tag !== "pi") return refuse(`a λ cannot have type ${showV(ctx, type)}`);
    const [inner, x] = bind(ctx, t.name, type.dom);
    return check(inner, t.body, inst(type.cod, x));
  }
  if (t.tag === "rec") {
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
  if (t.tag === "con") return checkCon(ctx, t, type);
  if (t.tag === "let") {
    isType(ctx, t.type);
    const ty = evaluate(ctx.env, t.type);
    check(ctx, t.value, ty);
    return check(define(ctx, t.name, ty, evaluate(ctx.env, t.value)), t.body, type);
  }
  const actual = infer(ctx, t);
  if (!convType(ctx, actual, type)) {
    refuse(`${show(t, ctx.names)} has type ${showV(ctx, actual)}, not ${showV(ctx, type)}`);
  }
}

// A constructor stores only its fields. The parameters come from the
// type it is checked against, and its indices must then come out equal.
function checkCon(ctx: Ctx, t: Extract<Term, { tag: "con" }>, type: Val): void {
  if (type.tag !== "data" || type.name !== t.sort) return refuse(`${t.con} cannot have type ${showV(ctx, type)}`);
  const e = dataOf(t.sort);
  const k = e.decl.cons.findIndex((c) => c.name === t.con);
  if (k < 0) return refuse(`${t.sort} has no constructor ${t.con}`);
  const fields = e.decl.cons[k]!.fields.length;
  if (t.args.length !== fields) return refuse(`${t.con} takes ${fields} field(s), got ${t.args.length}`);
  let tel = evaluate({ vals: [], levels: levelMap(e.decl.levels, type.levels) }, e.conTypes[k]!);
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
// The judge: are two values equal? (chapter 7)
// ---------------------------------------------------------------------

// a and b are values of the type `type`. The type decides how to compare.
export function conv(ctx: Ctx, type: Val, a: Val, b: Val): boolean {
  if (type.tag === "pi") {
    if (!rules.eta && (a.tag === "lam") !== (b.tag === "lam")) return false;
    const [inner, x] = bind(ctx, type.name, type.dom); // eta: compare f x with g x
    return conv(inner, inst(type.cod, x), apply(a, x), apply(b, x));
  }
  if (type.tag === "recty") {
    if (!rules.eta && (a.tag === "rec") !== (b.tag === "rec")) return false;
    // eta: compare field by field. A record type with no fields has
    // nothing to compare, so all its values are equal.
    return type.fields.every((f) => conv(ctx, fieldType(type, a, f.name), project(a, f.name), project(b, f.name)));
  }
  if (type.tag === "type") return convType(ctx, a, b);
  if (a.tag === "con" && b.tag === "con" && type.tag === "data") {
    if (a.con !== b.con) return false;
    const e = dataOf(a.sort);
    const k = e.decl.cons.findIndex((c) => c.name === a.con);
    let tel = evaluate({ vals: [], levels: levelMap(e.decl.levels, type.levels) }, e.conTypes[k]!);
    for (const p of type.args.slice(0, e.decl.params.length)) tel = open(tel, p);
    return a.args.every((x, i) => {
      if (tel.tag !== "pi" || !conv(ctx, tel.dom, x, b.args[i]!)) return false;
      tel = inst(tel.cod, x);
      return true;
    });
  }
  return a.tag === "neu" && b.tag === "neu" && convNeu(ctx, a, b) !== null;
}

// a and b are types.
export function convType(ctx: Ctx, a: Val, b: Val): boolean {
  if (a.tag === "type" && b.tag === "type") return levelEq(a.level, b.level);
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
  if (a.tag === "data" && b.tag === "data") {
    if (a.name !== b.name || !a.levels.every((l, i) => levelEq(l, b.levels[i]!))) return false;
    const d = lookup(a.name);
    const former = (d.tag === "data" ? d.entry?.former : undefined) ?? pending.get(a.name)!;
    let tel = evaluate({ vals: [], levels: levelMap(d.levels, a.levels) }, former);
    return a.args.every((x, i) => {
      if (tel.tag !== "pi" || !conv(ctx, tel.dom, x, b.args[i]!)) return false;
      tel = inst(tel.cod, x);
      return true;
    });
  }
  return a.tag === "neu" && b.tag === "neu" && convNeu(ctx, a, b) !== null;
}

// Two stuck values: same head, same eliminations, and equal arguments.
// Returns their type when they are equal, null when they are not.
function convNeu(ctx: Ctx, a: Extract<Val, { tag: "neu" }>, b: Extract<Val, { tag: "neu" }>): Val | null {
  const [ha, hb] = [a.head, b.head];
  let type: Val;
  if (ha.tag === "var" && hb.tag === "var" && ha.lvl === hb.lvl) {
    type = ctx.types[ctx.names.length - 1 - ha.lvl]!;
  } else if (ha.tag === "axiom" && hb.tag === "axiom" && ha.name === hb.name) {
    if (!ha.levels.every((l, i) => levelEq(l, hb.levels[i]!))) return null;
    const d = lookup(ha.name);
    if (d.tag !== "axiom") return null;
    type = evaluate({ vals: [], levels: levelMap(d.levels, ha.levels) }, d.type);
  } else return null;
  if (a.spine.length !== b.spine.length) return null;
  for (let i = 0; i < a.spine.length; i++) {
    const [fa, fb] = [a.spine[i]!, b.spine[i]!];
    const here: Val = { tag: "neu", head: ha, spine: a.spine.slice(0, i) };
    if (fa.tag === "app" && fb.tag === "app") {
      if (type.tag !== "pi" || !conv(ctx, type.dom, fa.arg, fb.arg)) return null;
      type = inst(type.cod, fa.arg);
    } else if (fa.tag === "proj" && fb.tag === "proj" && fa.field === fb.field) {
      if (type.tag !== "recty") return null;
      type = fieldType(type, here, fa.field);
    } else if (fa.tag === "elim" && fb.tag === "elim" && fa.sort === fb.sort) {
      const e = dataOf(fa.sort);
      let et = evaluate({ vals: [], levels: levelMap(elimLevels(e.decl), fa.levels) }, e.elimType);
      for (let j = 0; j < fa.args.length; j++) {
        if (et.tag !== "pi" || !conv(ctx, et.dom, fa.args[j]!, fb.args[j]!)) return null;
        et = inst(et.cod, fa.args[j]!);
      }
      type = open(et, here);
    } else return null;
  }
  return type;
}

// ---------------------------------------------------------------------
// Data types (chapter 8) and their eliminators (chapter 9)
// ---------------------------------------------------------------------

const pending = new Map<string, Term>(); // formers of data types being checked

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

// Strict positivity, by grammar: a field that mentions D must be
//   D A̅ u̅   or   (y̅ : B̅) → D A̅ u̅
// with D nowhere in B̅ or u̅, and A̅ exactly the parameters.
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
    isType(emptyCtx(d.levels), former);
    for (const [k, c] of d.cons.entries()) {
      // Each field is a type, and it must fit in the data type's universe.
      let ctx = emptyCtx(d.levels);
      let t = conTypes[k]!;
      for (let i = 0; t.tag === "pi"; i++, t = t.cod) {
        const l = isType(ctx, t.dom);
        if (i >= d.params.length && rules.universe && !levelEq(lmax(l, d.level), d.level)) {
          refuse(`field ${t.name} of ${c.name} lives in Type ${show({ tag: "type", level: l }).slice(5)}, above ${show(Type(d.level))}`);
        }
        [ctx] = bind(ctx, t.name, evaluate(ctx.env, t.dom));
      }
      isType(ctx, t);
    }
  } catch (err) {
    env.delete(d.name);
    throw err;
  } finally {
    pending.delete(d.name);
  }

  // The eliminator's type, derived from the declaration (chapter 9).
  const [kappa] = elimLevels(d).slice(-1) as [string];
  const M = fresh("M", taken);
  const x = fresh("x", taken);
  const rec = (c: Con): Binder[] => c.fields.filter(([, t]) => mentionsData(t, d.name));
  const method = (c: Con): string => fresh(`m_${c.name}`, taken);
  const methods = d.cons.map(method);
  const ihName = new Map(d.cons.flatMap((c) => rec(c).map(([f]) => [`${c.name}.${f}`, fresh(`ih_${f}`, taken)] as const)));
  const motive = Pis(d.indices, Pi(x, D(...P, ...d.indices.map(([n]) => v(n))), Type(lv(kappa))));
  const conOf = (c: Con): Term => con(d.name, c.name, ...c.fields.map(([n]) => v(n)));
  const methodType = (c: Con): Term =>
    Pis(
      [...c.fields, ...rec(c).map(([f, t]): Binder => [ihName.get(`${c.name}.${f}`)!, ihType(t, M, f, d.params.length)])],
      app(v(M), ...c.targets, conOf(c)),
    );
  const I = d.indices.map(([n]) => v(n));
  const elimType = Pis(
    [...d.params, [M, motive], ...d.cons.map((c, k): Binder => [methods[k]!, methodType(c)]), ...d.indices, [x, D(...P, ...I)]],
    app(v(M), ...I, v(x)),
  );

  // Iota, one rule per constructor: elim … (c f̅) computes to the method
  // for c, at the fields, and at one recursive result per recursive field.
  const E = app(elim(d.name, ...own, lv(kappa)), ...P, v(M), ...methods.map(v));
  const iota = d.cons.map((c, k) =>
    Lam(
      [...d.params.map(([n]) => n), M, ...methods, ...c.fields.map(([n]) => n)].join(" "),
      app(v(methods[k]!), ...c.fields.map(([n]) => v(n)), ...rec(c).map(([f, t]) => ihValue(t, E, f, d.params.length))),
    ),
  );

  env.set(d.name, { tag: "data", levels: d.levels, entry: { decl: d, former, conTypes, elimType, iota } });
}

// For a recursive field f : (y̅ : B̅) → D A̅ u̅, its induction hypothesis
// has type (y̅ : B̅) → M u̅ (f y̅) ...
function ihType(t: Term, M: string, f: string, params: number, depth = 0): Term {
  if (t.tag === "pi") return { ...t, cod: ihType(t.cod, M, f, params, depth + 1) };
  const ys = Array.from({ length: depth }, (_, i) => bvar(depth - 1 - i));
  return app(v(M), ...spine(t)[1].slice(params), app(v(f), ...ys));
}

// ... and value λ y̅. elim … u̅ (f y̅).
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
  const rule = evaluate({ vals: [], levels: levelMap(elimLevels(e.decl), levels) }, e.iota[k]!);
  const before = args.slice(0, e.decl.params.length + 1 + e.decl.cons.length);
  return [...before, ...target.args].reduce(apply, rule);
}

// ---------------------------------------------------------------------
// Declarations: the only way into the environment
// ---------------------------------------------------------------------

export function addAxiom(name: string, type: Term, levels: string[] = []): void {
  fuel.left = fuel.budget;
  if (env.has(name)) refuse(`${name} is already declared`);
  isType(emptyCtx(levels), type);
  env.set(name, { tag: "axiom", levels, type });
}

// A definition: the value must have the stated type. While the value is
// checked, the definition's own name is not in scope yet.
export function addDef(name: string, type: Term, value: Term, levels: string[] = []): void {
  fuel.left = fuel.budget;
  if (env.has(name)) refuse(`${name} is already declared`);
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

// Infer the type of a closed term, and print it as a term.
export function typeOf(t: Term, levels: string[] = []): Term {
  fuel.left = fuel.budget;
  return quote(0, infer(emptyCtx(levels), t));
}

// Run a closed term to its normal form.
export function normalize(t: Term): Term {
  fuel.left = fuel.budget;
  return quote(0, evaluate({ vals: [], levels: {} }, t));
}

// Are two closed terms equal, at a type?
export function equal(type: Term, a: Term, b: Term): boolean {
  fuel.left = fuel.budget;
  const ctx = emptyCtx();
  isType(ctx, type);
  const ty = evaluate(ctx.env, type);
  check(ctx, a, ty);
  check(ctx, b, ty);
  return conv(ctx, ty, evaluate(ctx.env, a), evaluate(ctx.env, b));
}
