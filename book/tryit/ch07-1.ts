import { Lam, Type, v, c, app, arrow, attempt } from "./terms.ts";
import { addAxiom, addDef, typeOf } from "./kernel2.ts";

addAxiom("A", Type(0));
addAxiom("B", Type(0));

// A definition has a name, a type and a value.
attempt("def Same", () => addDef("Same", arrow(Type(0), Type(0)), Lam("X", v("X"))));
attempt("def AlwaysA", () => addDef("AlwaysA", arrow(Type(0), Type(0)), Lam("X", c("A"))));
attempt("def bad", () => addDef("bad", arrow(Type(0), Type(0)), Lam("X", Type(0))));

// Chapter 5's failure, again. Same A computes to A.
attempt("Same A → A", () => addDef("ok", arrow(app(c("Same"), c("A")), c("A")), Lam("a", v("a"))));
attempt("Same A → B", () => addDef("no", arrow(app(c("Same"), c("A")), c("B")), Lam("a", v("a"))));
attempt("type of ok", () => typeOf(c("ok")));
