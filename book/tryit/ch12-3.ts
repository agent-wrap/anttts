import { v, c, Type, i0, Pi, Pis, Lam, PLam, app, at, arrow, Path, attempt } from "./terms4.ts";
import { addAxiom, addDef, normalize } from "./kernel4.ts";

addAxiom("A", Type(0));
addAxiom("B", Type(0));
const A = c("A"), B = c("B");
const f = v("f"), x = v("x"), y = v("y");

// Chapter 10's cong, for paths: at each point i, apply f.
addDef("ap", Pis([["f", arrow(A, B)], ["x", A], ["y", A]], arrow(Path(A, x, y), Path(B, app(f, x), app(f, y)))),
  Lam("f x y p", PLam("i", app(f, at(v("p"), v("i"))))));

addAxiom("a", A);
addAxiom("b", A);
addAxiom("p", Path(A, c("a"), c("b")));
addAxiom("g", arrow(A, B));
const apgp = app(c("ap"), c("g"), c("a"), c("b"), c("p"));
attempt("ap g a b p", () => normalize(apgp));
attempt("(ap g a b p) @ 0", () => normalize(at(apgp, i0)));

// Equal functions agree at every point: a path of functions, applied.
attempt("happly", () => addDef("happly",
  Pis([["f", arrow(A, B)], ["h", arrow(A, B)]], arrow(Path(arrow(A, B), f, v("h")), Pi("x", A, Path(B, app(f, x), app(v("h"), x))))),
  Lam("f h q x", PLam("i", app(at(v("q"), v("i")), x)))));
