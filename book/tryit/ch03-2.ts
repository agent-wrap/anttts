import { base, arrow, bvar, lam, app, check, attempt } from "./ch03.ts";

const A = base("A");
const self = lam("x", app(bvar(0), bvar(0))); // λ x. x x

attempt("λ x. x x : A → A", () => check([], self, arrow(A, A)));
attempt("λ x. x x : (A → A) → A", () => check([], self, arrow(arrow(A, A), A)));
