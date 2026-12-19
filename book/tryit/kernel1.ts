// The kernel after chapters 4 and 5: one grammar for terms and types,
// checking in two directions, and equality that only compares trees.

import { type Term, type Binder, type Level, Type, lvl, lsuc, lmax, levelEq, wholeLevel, shift, instantiate, substLevels, show, refuse } from "./terms.ts";

// The environment: every name checked so far, with its level parameters and type.
export type Decl = { levels: string[]; type: Term };
export const env = new Map<string, Decl>();

// ctx[i] is #i: its name, for messages, and its type, as written at its binder.
export type Ctx = Binder[];

// The level parameters of the declaration being checked.
let params: string[] = [];

// Two terms are equal when they are the same tree. Chapter 7 replaces this.
export function sameTree(a: Term, b: Term): boolean {
  if (a.tag === "type" && b.tag === "type") return levelEq(a.level, b.level);
  if (a.tag === "var" && b.tag === "var") return a.idx === b.idx;
  if (a.tag === "const" && b.tag === "const") {
    return a.name === b.name && a.levels.every((l, i) => levelEq(l, b.levels[i] ?? l));
  }
  if (a.tag === "app" && b.tag === "app") return sameTree(a.fn, b.fn) && sameTree(a.arg, b.arg);
  if (a.tag === "lam" && b.tag === "lam") return sameTree(a.body, b.body);
  if (a.tag === "pi" && b.tag === "pi") return sameTree(a.dom, b.dom) && sameTree(a.cod, b.cod);
  if (a.tag === "the" && b.tag === "the") return sameTree(a.type, b.type) && sameTree(a.term, b.term);
  return false;
}

function inScope(l: Level): void {
  wholeLevel(l);
  for (const name of Object.keys(l.vars)) {
    if (!params.includes(name)) refuse(`level ${name} is not a parameter here`);
  }
}

// A term is a type when its own type is Type ℓ. Returns ℓ.
export function isType(ctx: Ctx, t: Term): Level {
  const ty = infer(ctx, t);
  return ty.tag === "type" ? ty.level : refuse(`${show(t, names(ctx))} is not a type`);
}

const names = (ctx: Ctx): string[] => ctx.map(([n]) => n);

// infer: work out the type of t. Only some terms can do this.
export function infer(ctx: Ctx, t: Term): Term {
  switch (t.tag) {
    case "type":
      inScope(t.level);
      return Type(lsuc(t.level)); // TYPE: Type ℓ : Type (ℓ + 1)
    case "var": {
      const b = ctx[t.idx]; // VAR: look it up, and lift it to where we are
      return b === undefined ? refuse(`#${t.idx} is not in scope`) : shift(b[1], t.idx + 1);
    }
    case "const": {
      const d = env.get(t.name) ?? refuse(`${t.name} is not declared`); // CONST
      if (t.levels.length !== d.levels.length) refuse(`${t.name} takes ${d.levels.length} level(s)`);
      t.levels.forEach(inScope);
      const map: Record<string, Level> = {};
      d.levels.forEach((p, i) => (map[p] = t.levels[i] ?? lvl(0)));
      return substLevels(d.type, map);
    }
    case "pi": {
      const l1 = isType(ctx, t.dom); // PI: both halves are types
      const l2 = isType([[t.name, t.dom], ...ctx], t.cod);
      return Type(lmax(l1, l2));
    }
    case "app": {
      const fnType = infer(ctx, t.fn); // APP: infer the function, check the argument
      if (fnType.tag !== "pi") return refuse(`${show(t.fn, names(ctx))} is not a function`);
      check(ctx, t.arg, fnType.dom);
      return instantiate(fnType.cod, t.arg); // the argument goes INTO the type
    }
    case "the":
      isType(ctx, t.type); // THE: check against the type it states
      check(ctx, t.term, t.type);
      return t.type;
    case "lam":
      return refuse(`cannot infer a type for ${show(t, names(ctx))}; wrap it in the`);
    case "free":
      return refuse(`${t.name} is a free name`);
    default:
      return refuse(`kernel1 does not know ${t.tag}`);
  }
}

// check: does t have this type? Every term can do this.
export function check(ctx: Ctx, t: Term, type: Term): void {
  if (t.tag === "lam") {
    // LAM: open the function type, and check the body against its codomain
    if (type.tag !== "pi") return refuse(`a λ cannot have type ${show(type, names(ctx))}`);
    return check([[t.name, type.dom], ...ctx], t.body, type.cod);
  }
  const actual = infer(ctx, t); // SWITCH: infer, then compare
  if (!sameTree(actual, type)) {
    refuse(`${show(t, names(ctx))} has type ${show(actual, names(ctx))}, not ${show(type, names(ctx))}`);
  }
}

// Declare a name with a type and no value: an assumption.
export function addAxiom(name: string, type: Term, levels: string[] = []): void {
  if (env.has(name)) refuse(`${name} is already declared`);
  params = levels;
  try {
    isType([], type);
  } finally {
    params = [];
  }
  env.set(name, { levels, type });
}

// Check a closed term against a closed type, under level parameters.
export function prove(statement: Term, proof: Term, levels: string[] = []): Term {
  params = levels;
  try {
    isType([], statement);
    check([], proof, statement);
  } finally {
    params = [];
  }
  return statement;
}
