import { base, arrow, bvar, lam, app, the, infer, attempt } from "./ch03.ts";

const A = base("A");
const ctx: [string, typeof A][] = [["a", A]];
const id = lam("x", bvar(0));

// A redex: the function is a λ, so APP cannot infer its type.
attempt("(λ x. x) a", () => infer(ctx, app(id, bvar(0))));

// Say what the λ is, and it can.
attempt("(the (A → A) id) a", () => infer(ctx, app(the(arrow(A, A), id), bvar(0))));
