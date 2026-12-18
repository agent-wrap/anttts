import { c, Type, I, i0, i1, Pi, arrow, the, DLam, coe, data, con, lvl, RecTy, rec, app, attempt } from "./terms4.ts";
import { addAxiom, addData, typeOf, normalize, equal } from "./kernel4.ts";

addAxiom("A", Type(0));
addAxiom("B", Type(0));
addAxiom("a", c("A"));
addAxiom("f", arrow(c("A"), c("B")));
addData({ name: "Bool", levels: [], params: [], indices: [], level: lvl(0), cons: [{ name: "true", fields: [], targets: [] }, { name: "false", fields: [], targets: [] }] });
const A = c("A"), B = c("B"), a = c("a"), f = c("f");

// coe r s (z. A) t moves t from A at r to A at s.
attempt("coe 0 0 (z. A) a", () => normalize(coe(i0, i0, "z", A, a)));
attempt("coe 0 1 (z. A) a", () => normalize(coe(i0, i1, "z", A, a)));
attempt("is that a?", () => equal(A, coe(i0, i1, "z", A, a), a));

// The rule depends on the type former of the line.
attempt("at Type 0", () => normalize(coe(i0, i1, "z", Type(0), A)));
attempt("at Bool", () => normalize(coe(i0, i1, "z", data("Bool"), con("Bool", "true"))));
attempt("at A → B", () => normalize(coe(i0, i1, "z", arrow(A, B), f)));
attempt("at {x : A; y : B}", () => normalize(coe(i0, i1, "z", RecTy([["x", A], ["y", B]]), rec(["x", a], ["y", app(f, a)]))));
attempt("along 𝕀 → A", () => typeOf(coe(i0, i1, "z", Pi("i", I, A), the(Pi("i", I, A), DLam("i", a)))));
