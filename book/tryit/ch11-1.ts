import { Pi, arrow, the, app, c, Type, I, i1, DLam, attempt } from "./terms4.ts";
import { addAxiom, typeOf, sortOf, normalize } from "./kernel4.ts";

addAxiom("A", Type(0));
addAxiom("a", c("A"));
const A = c("A"), a = c("a");

// 𝕀 is not a type. A Π over it is a pretype: it has no universe.
attempt("sort of A → A", () => sortOf(arrow(A, A)));
attempt("sort of (i : 𝕀) → A", () => sortOf(Pi("i", I, A)));
attempt("sort of 𝕀", () => sortOf(I));
attempt("𝕀 → A in Type 1", () => typeOf(the(Type(1), Pi("i", I, A))));

// A line: a function on 𝕀. It takes a dimension, not a term.
const line = the(Pi("i", I, A), DLam("i", a));
attempt("the line", () => typeOf(line));
attempt("the line at 1", () => normalize(app(line, i1)));
attempt("the line at a", () => typeOf(app(line, a)));
