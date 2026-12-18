import { Pi, Type, v, c, app, arrow, attempt } from "./terms.ts";
import { addAxiom, prove } from "./kernel1.ts";

// Numbers, and a statement about each number: "n is even".
addAxiom("N", Type(0));
addAxiom("zero", c("N"));
addAxiom("suc", arrow(c("N"), c("N")));
addAxiom("Even", arrow(c("N"), Type(0)));
// Two ways to know a number is even. These are the rules of evenness.
addAxiom("even0", app(c("Even"), c("zero")));
addAxiom("even2", Pi("n", c("N"), arrow(app(c("Even"), v("n")), app(c("Even"), app(c("suc"), app(c("suc"), v("n")))))));

const suc = (n: ReturnType<typeof c>) => app(c("suc"), n);
const two = suc(suc(c("zero")));
const proof = app(c("even2"), c("zero"), c("even0"));

attempt("Even 2", () => prove(app(c("Even"), two), proof));
attempt("Even 1", () => prove(app(c("Even"), suc(c("zero"))), proof));
attempt("Even 4", () => prove(app(c("Even"), suc(suc(two))), app(c("even2"), two, proof)));
