import { Pi, Lam, Type, v, arrow, app, the, attempt } from "./terms.ts";
import { infer, prove } from "./kernel1.ts";

const idType = Pi("A", Type(0), arrow(v("A"), v("A")));
const id = Lam("A x", v("x"));

attempt("Type 0", () => infer([], Type(0)));
attempt("idType", () => infer([], idType));
attempt("id : idType", () => prove(idType, id));
attempt("id Type 0", () => infer([], app(the(idType, id), Type(0))));
attempt("id (Type 0 → Type 0)", () => infer([], app(the(idType, id), arrow(Type(0), Type(0)))));
