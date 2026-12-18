// Two small types and one transport, shared by the blocks of chapter 16.

import { type Term, Type, Lam, lvl, v, app, arrow, at, c, i0, i1, coe, data, con, elim, Path, RecTy, rec } from "./terms4.ts";
import { addData, addDef } from "./kernel4.ts";

// Empty has no constructor, so a closed term of type Empty is a
// proof of false.
addData({ name: "Empty", levels: [], params: [], indices: [], level: lvl(0), cons: [] });
addData({
  name: "Bool", levels: [], params: [], indices: [], level: lvl(0),
  cons: [{ name: "true", fields: [], targets: [] }, { name: "false", fields: [], targets: [] }],
});

export const Empty = data("Empty");
export const Bool = data("Bool");
export const tt = con("Bool", "true");
export const ff = con("Bool", "false");

// The record with no fields has one value, rec(). It is easy to have.
export const Unit = RecTy([]);
export const unit = rec();

// F true is Unit and F false is Empty. A path p from true to false
// gives a line of types z. F (p @ z) from Unit to Empty, and coe moves
// rec() along it.
const F = Lam("b", app(elim("Bool", lvl(1)), Lam("_", Type(0)), Unit, Empty, v("b")));
addDef("F", arrow(Bool, Type(0)), F);
addDef("transport", arrow(Path(Bool, tt, ff), arrow(Unit, Empty)),
  Lam("p u", coe(i0, i1, "z", app(c("F"), at(v("p"), v("z"))), v("u"))));

export const transport = (p: Term): Term => app(c("transport"), p, unit);
