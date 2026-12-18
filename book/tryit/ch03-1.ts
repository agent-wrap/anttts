import { base, arrow, bvar, lam, app, check, infer, attempt } from "./ch03.ts";

const A = base("A");
const B = base("B");

// The identity, and the constant function, checked against types.
attempt("λ x. x : A → A", () => check([], lam("x", bvar(0)), arrow(A, A)));
attempt("λ x y. x : A → B → A", () => check([], lam("x", lam("y", bvar(1))), arrow(A, B, A)));
attempt("λ x y. x : A → B → B", () => check([], lam("x", lam("y", bvar(1))), arrow(A, B, B)));

// With f : A → B and a : A in scope, f a infers.
const ctx: [string, ReturnType<typeof base>][] = [["a", A], ["f", arrow(A, B)]];
attempt("f a", () => infer(ctx, app(bvar(1), bvar(0))));
attempt("a f", () => infer(ctx, app(bvar(0), bvar(1))));
attempt("f f", () => infer(ctx, app(bvar(1), bvar(1))));
