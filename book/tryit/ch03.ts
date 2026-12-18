// Chapter 3 — The arrow. Two directions, four rules.

export type Type =
  | { kind: "base"; name: string } // A, B: a type we do not look inside
  | { kind: "arrow"; from: Type; to: Type }; // A → B

export type Expr =
  | { kind: "var"; idx: number } // #0 is the nearest binder (chapter 2)
  | { kind: "lam"; name: string; body: Expr } // λ x. body: no type on x
  | { kind: "app"; fn: Expr; arg: Expr }
  | { kind: "the"; type: Type; term: Expr }; // the T e: "e, which has type T"

export const base = (name: string): Type => ({ kind: "base", name });
export const arrow = (from: Type, ...rest: Type[]): Type =>
  rest.length === 0 ? from : { kind: "arrow", from, to: arrow(rest[0]!, ...rest.slice(1)) };
export const bvar = (idx: number): Expr => ({ kind: "var", idx });
export const lam = (name: string, body: Expr): Expr => ({ kind: "lam", name, body });
export const app = (fn: Expr, ...args: Expr[]): Expr => args.reduce<Expr>((f, arg) => ({ kind: "app", fn: f, arg }), fn);
export const the = (type: Type, term: Expr): Expr => ({ kind: "the", type, term });

export function showT(t: Type, nested = false): string {
  if (t.kind === "base") return t.name;
  const s = `${showT(t.from, true)} → ${showT(t.to)}`;
  return nested ? `(${s})` : s;
}

// The binder names are only for printing. scope[0] names #0.
export function show(e: Expr, scope: string[] = [], nested = false): string {
  const wrap = (s: string): string => (nested ? `(${s})` : s);
  switch (e.kind) {
    case "var":
      return scope[e.idx] ?? `#${e.idx}`;
    case "lam": {
      const names: string[] = [];
      let body: Expr = e;
      while (body.kind === "lam") {
        names.push(body.name);
        scope = [body.name, ...scope];
        body = body.body;
      }
      return wrap(`λ ${names.join(" ")}. ${show(body, scope)}`);
    }
    case "app":
      return wrap(`${show(e.fn, scope, e.fn.kind !== "app")} ${show(e.arg, scope, true)}`);
    case "the":
      return wrap(`the (${showT(e.type)}) ${show(e.term, scope, true)}`);
  }
}

// Two types are equal when they have the same shape.
export function typeEq(a: Type, b: Type): boolean {
  if (a.kind === "base" && b.kind === "base") return a.name === b.name;
  if (a.kind === "arrow" && b.kind === "arrow") return typeEq(a.from, b.from) && typeEq(a.to, b.to);
  return false;
}

export class Refusal extends Error {}
const refuse = (why: string): never => {
  throw new Refusal(why);
};

// ctx[i] is #i: its name, and its type.
export type Ctx = [name: string, type: Type][];

// infer: work out the type of e. Only some terms can.
export function infer(ctx: Ctx, e: Expr): Type {
  const names = ctx.map(([n]) => n);
  switch (e.kind) {
    case "var": {
      const entry = ctx[e.idx]; // VAR: look the index up
      return entry === undefined ? refuse(`#${e.idx} is not in scope`) : entry[1];
    }
    case "app": {
      const f = infer(ctx, e.fn); // APP: infer the function, check the argument
      if (f.kind !== "arrow") return refuse(`${show(e.fn, names)} is not a function`);
      check(ctx, e.arg, f.from);
      return f.to;
    }
    case "the":
      check(ctx, e.term, e.type); // THE: check against the type it states
      return e.type;
    case "lam":
      return refuse(`cannot infer a type for ${show(e, names)}`);
  }
}

// check: does e have type t? Every term can be checked.
export function check(ctx: Ctx, e: Expr, t: Type): void {
  const names = ctx.map(([n]) => n);
  if (e.kind === "lam") {
    // LAM: the type says what x is. Check the body under that.
    if (t.kind !== "arrow") return refuse(`${show(e, names)} is a function, but ${showT(t)} is not`);
    return check([[e.name, t.from], ...ctx], e.body, t.to);
  }
  const actual = infer(ctx, e); // SWITCH: infer, then compare
  if (!typeEq(actual, t)) refuse(`${show(e, names)} has type ${showT(actual)}, not ${showT(t)}`);
}

// Run one check and print the verdict on a line.
export function attempt(label: string, run: () => Type | void): void {
  try {
    const t = run();
    console.log(`${label.padEnd(22)} ${t === undefined ? "accepted" : `: ${showT(t)}`}`);
  } catch (err) {
    if (!(err instanceof Refusal)) throw err;
    console.log(`${label.padEnd(22)} refused: ${err.message}`);
  }
}
