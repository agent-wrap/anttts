import { v, c, Type, I, i0, i1, eq, Pi, Lam, the, DLam, PLam, app, at, arrow, hcom, Path, attempt } from "./terms4.ts";
import { addAxiom, addDef, normalize } from "./kernel4.ts";

addAxiom("A", Type(0));
addAxiom("B", Type(0));
addAxiom("a", c("A"));
addAxiom("b", c("A"));
addAxiom("d", c("A"));
const A = c("A"), a = c("a"), b = c("b"), d = c("d");
const i = v("i"), j = v("j");
const transType = Pi("p", Path(A, a, b), arrow(Path(A, b, d), Path(A, a, d)));

// The cap is p. The tube at i = 0 stays at a; the one at i = 1 is q.
attempt("trans", () => addDef("trans", transType,
  Lam("p q", PLam("i", hcom(i0, i1, A, [[eq(i, i0), "_", a], [eq(i, i1), "j", at(v("q"), j)]], at(v("p"), i))))));
attempt("trans, tube at d", () => addDef("trans′", transType,
  Lam("p q", PLam("i", hcom(i0, i1, A, [[eq(i, i0), "_", a], [eq(i, i1), "_", d]], at(v("p"), i))))));

addAxiom("p", Path(A, a, b));
addAxiom("q", Path(A, b, d));
const pq = app(c("trans"), c("p"), c("q"));
attempt("(trans p q) @ 0", () => normalize(at(pq, i0)));
attempt("(trans p q) @ 1", () => normalize(at(pq, i1)));
attempt("(trans p q) @ i", () => normalize(the(Pi("i", I, A), DLam("i", at(pq, i)))));

// At a function type, hcom works point by point.
addAxiom("f", arrow(A, c("B")));
attempt("hcom at A → B", () => normalize(hcom(i0, i1, arrow(A, c("B")), [], c("f"))));
