import { v, i0, i1, eq, and, or, top, attempt } from "./terms4.ts";
import { entails } from "./kernel4.ts";

const i = v("i"), j = v("j");
const ends = or(eq(i, i0), eq(i, i1)); // ∂i: "i is an end"

// entails(dims, φ, ψ): does ψ hold wherever φ holds?
attempt("⊤ ⊢ i = i", () => entails("i", top, eq(i, i)));
attempt("⊤ ⊢ ∂i", () => entails("i", top, ends));
attempt("i = 0 ⊢ ∂i", () => entails("i", eq(i, i0), ends));
attempt("i = j ∧ j = 1 ⊢ i = 1", () => entails("i j", and(eq(i, j), eq(j, i1)), eq(i, i1)));
attempt("∂i ⊢ ∂i", () => entails("i", ends, ends));
attempt("∂i ⊢ i = 0", () => entails("i", ends, eq(i, i0)));
attempt("i = 0 ∧ i = 1 ⊢ i = j", () => entails("i j", and(eq(i, i0), eq(i, i1)), eq(i, j)));
