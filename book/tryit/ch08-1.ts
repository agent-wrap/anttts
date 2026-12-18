import { Type, the, attempt } from "./terms.ts";
import { typeOf } from "./kernel2.ts";
import { N, zero, suc, num } from "./nat.ts";

attempt("ℕ", () => typeOf(N));
attempt("the ℕ (suc zero)", () => typeOf(the(N, suc(zero))));
attempt("the ℕ 3", () => typeOf(the(N, num(3))));
attempt("the ℕ (suc ℕ)", () => typeOf(the(N, suc(N))));
attempt("the (Type 0) zero", () => typeOf(the(Type(0), zero)));
attempt("suc zero, no the", () => typeOf(suc(zero)));
