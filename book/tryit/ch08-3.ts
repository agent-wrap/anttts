import { Type, lvl, app, arrow, data, attempt } from "./terms.ts";
import { addData } from "./kernel2.ts";
import { N } from "./nat.ts";

const simple = (name: string, field: ReturnType<typeof data>) => () =>
  addData({ name, levels: [], params: [], indices: [], level: lvl(0), cons: [{ name: "mk", fields: [["f", field]], targets: [] }] });

// A field may take arguments and return the type being declared...
attempt("Tree: f : ℕ → Tree", simple("Tree", arrow(N, data("Tree"))));
// ...but the type may not appear left of an arrow,
attempt("Bad: f : Bad → ℕ", simple("Bad", arrow(data("Bad"), N)));
// nor inside another type.
attempt("Nest: f : Wrap Nest", () => {
  addData({ name: "Wrap", levels: [], params: [["A", Type(0)]], indices: [], level: lvl(0), cons: [] });
  simple("Nest", app(data("Wrap"), data("Nest")))();
});
