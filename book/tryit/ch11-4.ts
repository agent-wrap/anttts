import { c, Type, I, i0, i1, eq, top, split, the, attempt } from "./terms4.ts";
import { addAxiom, typeOf } from "./kernel4.ts";

addAxiom("A", Type(0));
addAxiom("a", c("A"));
const A = c("A"), a = c("a");

// The face 0 = 1 never holds. What may stand in its body?
attempt("dead Type 0", () => typeOf(the(A, split([top, a], [eq(i0, i1), Type(0)]))));
attempt("dead 𝕀", () => typeOf(the(A, split([top, a], [eq(i0, i1), I]))));
attempt("dead 1", () => typeOf(the(A, split([top, a], [eq(i0, i1), i1]))));
