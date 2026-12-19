import { Type, attempt } from "./terms.ts";
import { prove } from "./kernel1.ts";

// A JavaScript number keeps 53 bits of digits. Past 2 ** 53, adding 1
// can leave the number as it was.
console.log("2 ** 60 + 1 === 2 ** 60:", 2 ** 60 + 1 === 2 ** 60);

// Predict: does the kernel accept Type ℓ : Type ℓ at these levels?
attempt("Type 2^60 : Type 2^60", () => prove(Type(2 ** 60), Type(2 ** 60)));
attempt("Type -2^60 : Type -2^60", () => prove(Type(-(2 ** 60)), Type(-(2 ** 60))));
attempt("Type 0.5 : Type 1.5", () => prove(Type(1.5), Type(0.5)));
attempt("Type 3 : Type 4", () => prove(Type(4), Type(3)));
