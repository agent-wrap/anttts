// Chapter 2 — Variables without names. An index counts binders outward.

export type Expr =
  | { kind: "var"; idx: number } // bound variable: #0 is the nearest binder
  | { kind: "free"; name: string } // free variable: bound by nothing in the term
  | { kind: "app"; fn: Expr; arg: Expr }
  | { kind: "lam"; body: Expr }; // the binder has no name

export const bvar = (idx: number): Expr => ({ kind: "var", idx });
export const free = (name: string): Expr => ({ kind: "free", name });
export const lam = (body: Expr): Expr => ({ kind: "lam", body });
export const app = (fn: Expr, ...args: Expr[]): Expr => args.reduce<Expr>((f, arg) => ({ kind: "app", fn: f, arg }), fn);

export function show(e: Expr, nested = false): string {
  const wrap = (s: string): string => (nested ? `(${s})` : s);
  switch (e.kind) {
    case "var":
      return `#${e.idx}`;
    case "free":
      return e.name;
    case "app":
      return wrap(`${show(e.fn, e.fn.kind === "lam")} ${show(e.arg, true)}`);
    case "lam":
      return wrap(`λ. ${show(e.body)}`);
  }
}

// Add `by` to every index that points outside the term.
// `cutoff` is how many binders of the term itself we are under.
export function shift(e: Expr, by: number, cutoff = 0): Expr {
  switch (e.kind) {
    case "var":
      return e.idx >= cutoff ? bvar(e.idx + by) : e;
    case "free":
      return e;
    case "app":
      return app(shift(e.fn, by, cutoff), shift(e.arg, by, cutoff));
    case "lam":
      return lam(shift(e.body, by, cutoff + 1));
  }
}

// Replace #0 by `a`, and renumber what pointed past the removed binder.
export function instantiate(e: Expr, a: Expr, depth = 0): Expr {
  switch (e.kind) {
    case "var":
      if (e.idx === depth) return shift(a, depth); // `a` moved under `depth` binders
      return e.idx > depth ? bvar(e.idx - 1) : e;
    case "free":
      return e;
    case "app":
      return app(instantiate(e.fn, a, depth), instantiate(e.arg, a, depth));
    case "lam":
      return lam(instantiate(e.body, a, depth + 1));
  }
}

// Chapter 1's interpreter. Beta is instantiate, and nothing renames.
export function step(e: Expr): Expr | null {
  switch (e.kind) {
    case "var":
    case "free":
      return null;
    case "lam": {
      const body = step(e.body);
      return body === null ? null : lam(body);
    }
    case "app": {
      if (e.fn.kind === "lam") return instantiate(e.fn.body, e.arg); // beta
      const fn = step(e.fn);
      if (fn !== null) return app(fn, e.arg);
      const arg = step(e.arg);
      return arg === null ? null : app(e.fn, arg);
    }
  }
}

export function normalize(e: Expr, cap = 1000): string {
  for (let i = 0; i < cap; i++) {
    const next = step(e);
    if (next === null) return show(e);
    e = next;
  }
  return `(still stepping after ${cap} steps)`;
}
