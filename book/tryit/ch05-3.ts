import { type Term, Pi, Lam, Type, v, c, app, arrow, attempt } from "./terms.ts";
import { addAxiom, infer, prove } from "./kernel1.ts";

addAxiom("A", Type(0));
const A = c("A");

// False: a proof of it would prove every X. Not: "A leads to False".
const False: Term = Pi("X", Type(0), v("X"));
const Not = (P: Term): Term => arrow(P, False);

attempt("False", () => infer([], False));
attempt("False → A", () => prove(arrow(False, A), Lam("f", app(v("f"), A))));
attempt("A → Not (Not A)", () => prove(arrow(A, Not(Not(A))), Lam("a k", app(v("k"), v("a")))));
