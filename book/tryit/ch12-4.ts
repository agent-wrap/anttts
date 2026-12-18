import { v, c, Type, I, i0, i1, eq, or, Pi, the, Ext, PLam, at, split, Path, attempt } from "./terms4.ts";
import { addAxiom, typeOf, equal } from "./kernel4.ts";

addAxiom("A", Type(0));
addAxiom("a", c("A"));
addAxiom("b", c("A"));
addAxiom("p", Path(c("A"), c("a"), c("b")));
const A = c("A"), a = c("a"), b = c("b"), p = c("p");
const i = v("i"), j = v("j");

// A square: p on two sides, and a and b, constant, on the other two.
const square = Ext("i j", A, [eq(j, i0), a], [eq(j, i1), b], [eq(i, i0), at(p, j)], [eq(i, i1), at(p, j)]);
attempt("⟨i j⟩ p @ j", () => typeOf(the(square, PLam("i j", at(p, j)))));
attempt("⟨i j⟩ p @ i", () => typeOf(the(square, PLam("i j", at(p, i)))));

// A face may mention only the dimensions that Ext binds.
attempt("j outside", () => typeOf(Pi("j", I, Ext("i", A, [eq(j, i0), a]))));
attempt("a face 0 = 1", () => typeOf(Ext("i", A, [eq(i0, i1), a])));

// One face ∂i with a split is the same type as Path A a b.
const oneFace = Ext("i", A, [or(eq(i, i0), eq(i, i1)), split([eq(i, i0), a], [eq(i, i1), b])]);
attempt("one face = two faces", () => equal(Type(0), oneFace, Path(A, a, b)));
