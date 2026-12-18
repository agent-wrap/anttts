import { Pi, Pis, Type, v, c, app, arrow, attempt } from "./terms.ts";
import { addAxiom, infer } from "./kernel1.ts";

// Numbers, and lists that know their length, as bare assumptions.
addAxiom("N", Type(0));
addAxiom("zero", c("N"));
addAxiom("suc", arrow(c("N"), c("N")));
addAxiom("Vec", arrow(Type(0), arrow(c("N"), Type(0))));
addAxiom("vnil", Pi("A", Type(0), app(c("Vec"), v("A"), c("zero"))));
addAxiom(
  "vcons",
  Pis([["A", Type(0)], ["n", c("N")]], arrow(v("A"), arrow(app(c("Vec"), v("A"), v("n")), app(c("Vec"), v("A"), app(c("suc"), v("n")))))),
);

const one = app(c("suc"), c("zero"));
const empty = app(c("vnil"), c("N"));
attempt("vcons N", () => infer([], app(c("vcons"), c("N"))));
attempt("vcons N zero", () => infer([], app(c("vcons"), c("N"), c("zero"))));
attempt("[zero]", () => infer([], app(c("vcons"), c("N"), c("zero"), c("zero"), empty)));
attempt("[zero], with n = 1", () => infer([], app(c("vcons"), c("N"), one, c("zero"), empty)));
