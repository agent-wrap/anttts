import { Pi, Type, v, c, app, arrow, lv, lvl, attempt } from "./terms.ts";
import { addAxiom, infer, prove } from "./kernel1.ts";

// One identity for every level α.
const idType = Pi("A", Type(lv("α")), arrow(v("A"), v("A")));
attempt("idType, under α", () => prove(Type(lv("α", 1)), idType, ["α"]));
addAxiom("id", idType, ["α"]);

attempt("id {0}", () => infer([], c("id", lvl(0))));
attempt("id {0} (Type 0)", () => infer([], app(c("id", lvl(0)), Type(0))));
attempt("id {1} (Type 0)", () => infer([], app(c("id", lvl(1)), Type(0))));

// No cumulativity: a type lives at exactly one level.
attempt("Type 0 : Type 1", () => prove(Type(1), Type(0)));
attempt("Type 0 : Type 2", () => prove(Type(2), Type(0)));
