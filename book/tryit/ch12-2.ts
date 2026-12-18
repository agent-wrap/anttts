import { v, c, Type, I, i0, i1, Pi, the, DLam, PLam, at, Path, attempt } from "./terms4.ts";
import { addAxiom, typeOf, normalize, equal } from "./kernel4.ts";

addAxiom("A", Type(0));
addAxiom("a", c("A"));
addAxiom("b", c("A"));
addAxiom("p", Path(c("A"), c("a"), c("b")));
const A = c("A"), a = c("a"), p = c("p");

// p is an axiom: it has no body. Its ends come from its type.
attempt("p @ 0", () => normalize(at(p, i0)));
attempt("p @ 1", () => normalize(at(p, i1)));
attempt("λ𝕀 i. p @ i", () => normalize(the(Pi("i", I, A), DLam("i", at(p, v("i"))))));
attempt("p @ a", () => typeOf(at(p, a)));
attempt("a @ 0", () => typeOf(at(a, i0)));

// Eta: p is ⟨i⟩ p @ i.
attempt("p = ⟨i⟩ p @ i", () => equal(Path(A, a, c("b")), p, PLam("i", at(p, v("i")))));
