import { v, c, Type, i0, i1, eq, Pi, Lam, PLam, app, at, arrow, coe, hcom, Path, type Term, attempt } from "./terms4.ts";
import { addAxiom, addDef, equal } from "./kernel4.ts";

addAxiom("A", Type(0));
addAxiom("a", c("A"));
const A = c("A"), a = c("a"), M = v("M");
const refl = PLam("_", a);

// J for paths: from M a refl, get M y p for every path p from a.
const Jtype = Pi("M", Pi("x", A, arrow(Path(A, a, v("x")), Type(0))),
  arrow(app(M, a, refl), Pi("y", A, Pi("p", Path(A, a, v("y")), app(M, v("y"), v("p"))))));

// fill i j: at i = 0 it is a, at i = 1 it is p @ j, and at j = 0 it is a.
const fill = (i: Term, j: Term): Term => hcom(i0, j, A, [[eq(i, i0), "_", a], [eq(i, i1), "k", at(v("p"), v("k"))]], a);

// Move d along the line i ↦ M (fill i 1) (⟨j⟩ fill i j), from refl to p.
attempt("J", () => addDef("J", Jtype,
  Lam("M d y p", coe(i0, i1, "i", app(M, fill(v("i"), i1), PLam("j", fill(v("i"), v("j")))), v("d")))));

addAxiom("N", Pi("x", A, arrow(Path(A, a, v("x")), Type(0))));
addAxiom("d", app(c("N"), a, refl));
attempt("J N d a refl = d?", () => equal(app(c("N"), a, refl), app(c("J"), c("N"), c("d"), a, refl), c("d")));
