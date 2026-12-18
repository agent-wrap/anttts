import { v, c, Type, I, Pi, the, Ext, PLam, Path, attempt } from "./terms4.ts";
import { addAxiom, typeOf, sortOf } from "./kernel4.ts";

addAxiom("A", Type(0));
addAxiom("a", c("A"));
addAxiom("b", c("A"));
const A = c("A"), a = c("a"), b = c("b");

// A line in A, as a pretype and as an extension type with no face.
attempt("(i : 𝕀) → A", () => sortOf(Pi("i", I, A)));
attempt("Ext (i). A []", () => sortOf(Ext("i", A)));

// Path A a b is an extension type with two faces.
attempt("Path A a b", () => Path(A, a, b));
attempt("its sort", () => sortOf(Path(A, a, b)));
attempt("⟨i⟩ a : Path A a a", () => typeOf(the(Path(A, a, a), PLam("i", a))));
attempt("⟨i⟩ a : Path A a b", () => typeOf(the(Path(A, a, b), PLam("i", a))));
attempt("⟨i⟩ i : Path A a b", () => typeOf(the(Path(A, a, b), PLam("i", v("i")))));
