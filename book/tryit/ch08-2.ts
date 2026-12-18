import { Type, lvl, lv, v, app, data, con, the, attempt } from "./terms.ts";
import { addData, typeOf } from "./kernel2.ts";
import { N, zero, suc } from "./nat.ts";

// A parameter: List A is a list of As, the same A all the way down.
attempt("List", () =>
  addData({
    name: "List", levels: ["α"], params: [["A", Type(lv("α"))]], indices: [], level: lv("α"),
    cons: [
      { name: "nil", fields: [], targets: [] },
      { name: "cons", fields: [["head", v("A")], ["tail", app(data("List", lv("α")), v("A"))]], targets: [] },
    ],
  }),
);
const ListN = app(data("List", lvl(0)), N);
attempt("[0, 1] : List ℕ", () => typeOf(the(ListN, con("List", "cons", zero, con("List", "cons", suc(zero), con("List", "nil"))))));

// An index: Vec A n has exactly n items. Each constructor says its n.
attempt("Vec", () =>
  addData({
    name: "Vec", levels: [], params: [["A", Type(0)]], indices: [["n", N]], level: lvl(0),
    cons: [
      { name: "vnil", fields: [], targets: [zero] },
      { name: "vcons", fields: [["k", N], ["head", v("A")], ["tail", app(data("Vec"), v("A"), v("k"))]], targets: [suc(v("k"))] },
    ],
  }),
);
const one = con("Vec", "vcons", zero, zero, con("Vec", "vnil"));
attempt("[0] : Vec ℕ 1", () => typeOf(the(app(data("Vec"), N, suc(zero)), one)));
attempt("[0] : Vec ℕ 2", () => typeOf(the(app(data("Vec"), N, suc(suc(zero))), one)));
