import { Lam, Type, v, c, app, arrow, attempt } from "./terms.ts";
import { addAxiom, prove } from "./kernel1.ts";

// Three statements we know nothing about.
addAxiom("A", Type(0));
addAxiom("B", Type(0));
const [A, B] = [c("A"), c("B")];

attempt("A → A", () => prove(arrow(A, A), Lam("a", v("a"))));
attempt("A → B → A", () => prove(arrow(A, arrow(B, A)), Lam("a b", v("a"))));
attempt("(A → B) → A → B", () => prove(arrow(arrow(A, B), arrow(A, B)), Lam("f a", app(v("f"), v("a")))));
attempt("A → B", () => prove(arrow(A, B), Lam("a", v("a"))));
