import { Lam, Type, v, c, app, arrow, the, attempt } from "./terms.ts";
import { addAxiom, prove } from "./kernel1.ts";

addAxiom("A", Type(0));
const A = c("A");

// (λ X. X) A is A, after one step of computation.
const alsoA = app(the(arrow(Type(0), Type(0)), Lam("X", v("X"))), A);

attempt("A → A", () => prove(arrow(A, A), Lam("a", v("a"))));
attempt("(λ X. X) A → A", () => prove(arrow(alsoA, A), Lam("a", v("a"))));
