import { v, c, Type, i0, i1, eq, and, or, top, split, attempt } from "./terms4.ts";
import { addAxiom, assuming } from "./kernel4.ts";

addAxiom("A", Type(0));
addAxiom("a", c("A"));
addAxiom("b", c("A"));
const A = c("A"), a = c("a"), b = c("b");
const i = v("i"), j = v("j");
const ab = split([eq(i, i0), a], [eq(i, i1), b]); // a at 0, b at 1

// assuming(dims, φ, A, t): check t : A under φ, one clause at a time,
// and print what t computes to in each clause.
attempt("ab, assuming ⊤", () => assuming("i", top, A, ab));
attempt("ab, assuming ∂i", () => assuming("i", or(eq(i, i0), eq(i, i1)), A, ab));
attempt("ab, assuming 0 = 1", () => assuming("i", eq(i0, i1), A, ab));
attempt("[i = 1 ↦ a]", () => assuming("i j", and(eq(i, j), eq(j, i1)), A, split([eq(i, i1), a])));
attempt("[⊤ ↦ a | i = 0 ↦ a]", () => assuming("i", top, A, split([top, a], [eq(i, i0), a])));
