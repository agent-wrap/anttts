import { Lam, Type, RecTy, rec, lvl, v, app, arrow, c, data, elim, the, attempt } from "./terms.ts";
import { addData, addDef, typeOf } from "./kernel2.ts";
import { N, zero, suc } from "./nat.ts";

// A type with no constructors: no value can be built.
addData({ name: "Empty", levels: [], params: [], indices: [], level: lvl(0), cons: [] });

// A motive that returns TYPES: IsZero zero is {}, IsZero (suc k) is Empty.
const isZero = Lam("n", app(elim("ℕ", lvl(1)), Lam("_", Type(0)), RecTy([]), Lam("k ih", data("Empty")), v("n")));
attempt("def IsZero", () => addDef("IsZero", arrow(N, Type(0)), isZero));

attempt("IsZero zero", () => typeOf(the(app(c("IsZero"), zero), rec())));
attempt("IsZero (suc zero)", () => typeOf(the(app(c("IsZero"), suc(zero)), rec())));
