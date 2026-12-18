import { v, c, Type, i0, i1, Pis, Lam, app, at, arrow, coe, Path, attempt } from "./terms4.ts";
import { addAxiom, addDef, typeOf, normalize } from "./kernel4.ts";

addAxiom("A", Type(0));
const A = c("A"), P = v("P"), x = v("x"), y = v("y");

// Move a value of P x to P y along a path from x to y.
attempt("subst", () => addDef("subst",
  Pis([["P", arrow(A, Type(0))], ["x", A], ["y", A], ["q", Path(A, x, y)]], arrow(app(P, x), app(P, y))),
  Lam("P x y q u", coe(i0, i1, "z", app(P, at(v("q"), v("z"))), v("u")))));

// The same, from 1 to 0: the value is at the wrong end.
attempt("subst, backwards", () => addDef("subst′",
  Pis([["P", arrow(A, Type(0))], ["x", A], ["y", A], ["q", Path(A, x, y)]], arrow(app(P, x), app(P, y))),
  Lam("P x y q u", coe(i1, i0, "z", app(P, at(v("q"), v("z"))), v("u")))));

addAxiom("a", A);
addAxiom("b", A);
addAxiom("p", Path(A, c("a"), c("b")));
addAxiom("Q", arrow(A, Type(0)));
addAxiom("u", app(c("Q"), c("a")));
const moved = app(c("subst"), c("Q"), c("a"), c("b"), c("p"), c("u"));
attempt("its type", () => typeOf(moved));
attempt("its value", () => normalize(moved));
