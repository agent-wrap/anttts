import { Lam, Type, v, c, app, arrow, Let, the, attempt } from "./terms.ts";
import { addAxiom, addDef, typeOf } from "./kernel2.ts";

addAxiom("A", Type(0));
addAxiom("g", arrow(c("A"), c("A")));

// A definition cannot use its own name: it is not in scope yet.
attempt("def loop", () => addDef("loop", arrow(c("A"), c("A")), Lam("x", app(c("loop"), v("x")))));

// let names a value inside one term. The judge sees through it.
const twice = Let("h", arrow(c("A"), c("A")), Lam("x", app(c("g"), app(c("g"), v("x")))), Lam("y", app(v("h"), app(v("h"), v("y")))));
attempt("let", () => typeOf(the(arrow(c("A"), c("A")), twice)));
