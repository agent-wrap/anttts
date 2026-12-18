import { type Expr, bvar, lam, app, show } from "./ch02.ts";

// Normalization by evaluation for chapter 2's terms, in 25 lines.
// A value is a closure, or a variable stuck with arguments.
type Val = { tag: "lam"; env: Val[]; body: Expr } | { tag: "neu"; level: number; args: Val[] };

function evaluate(env: Val[], e: Expr): Val {
  switch (e.kind) {
    case "var":
      return env[e.idx]!;
    case "lam":
      return { tag: "lam", env, body: e.body };
    case "app":
      return apply(evaluate(env, e.fn), evaluate(env, e.arg));
    case "free":
      throw new Error("no free names here");
  }
}

function apply(f: Val, a: Val): Val {
  if (f.tag === "lam") return a; // TODO: run the body, with a as #0
  return { tag: "neu", level: f.level, args: [...f.args, a] };
}

// Back to a term. depth counts the binders we are under. A variable's
// level counts binders from the outside; an index counts from the inside.
function quote(depth: number, x: Val): Expr {
  if (x.tag === "lam") return lam(quote(depth + 1, apply(x, { tag: "neu", level: depth, args: [] })));
  const head = bvar(x.level); // TODO: turn the level into an index
  return app(head, ...x.args.map((a) => quote(depth, a)));
}

const nf = (e: Expr): string => show(quote(0, evaluate([], e)));
const two = lam(lam(app(bvar(1), app(bvar(1), bvar(0)))));
const three = lam(lam(app(bvar(1), app(bvar(1), app(bvar(1), bvar(0))))));
const plus = lam(lam(lam(lam(app(bvar(3), bvar(1), app(bvar(2), bvar(1), bvar(0)))))));
const check = (got: string, want: string): void => console.log(`${got === want ? "✓" : "✗"} ${got}`);
check(nf(lam(lam(bvar(1)))), "λ. λ. #1");
check(nf(app(plus, two, three)), "λ. λ. #1 (#1 (#1 (#1 (#1 #0))))");
