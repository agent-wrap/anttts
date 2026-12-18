// Equality as a data type, and cong, for chapter 10.

import { type Term, Type, Pis, Lam, lvl, lv, v, app, arrow, c, data, con, elim } from "./terms.ts";
import { addData, addDef } from "./kernel2.ts";

// Id A x y: the type of proofs that x and y are equal. Its one
// constructor, refl, builds Id A x x, and nothing else.
addData({
  name: "Id",
  levels: ["α"],
  params: [["A", Type(lv("α"))], ["x", v("A")]],
  indices: [["y", v("A")]],
  level: lv("α"),
  cons: [{ name: "refl", fields: [], targets: [v("x")] }],
});

export const Id = (A: Term, x: Term, y: Term): Term => app(data("Id", lvl(0)), A, x, y);
export const refl = con("Id", "refl");

// Equal inputs give equal outputs: from x = y, get f x = f y.
addDef(
  "cong",
  Pis([["A", Type(0)], ["B", Type(0)], ["f", arrow(v("A"), v("B"))], ["x", v("A")], ["y", v("A")]],
    arrow(Id(v("A"), v("x"), v("y")), Id(v("B"), app(v("f"), v("x")), app(v("f"), v("y"))))),
  Lam("A B f x y p", app(elim("Id", lvl(0), lvl(0)), v("A"), v("x"), Lam("y′ _", Id(v("B"), app(v("f"), v("x")), app(v("f"), v("y′")))), refl, v("y"), v("p"))),
);

export const cong = (A: Term, B: Term, f: Term, x: Term, y: Term, p: Term): Term => app(c("cong"), A, B, f, x, y, p);
