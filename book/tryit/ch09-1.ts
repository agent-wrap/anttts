import { lvl, arrow, data, elim, show } from "./terms.ts";
import { addData, typeOf } from "./kernel2.ts";
import { N } from "./nat.ts";
import "./list.ts";

console.log(`elim ℕ {0} :\n  ${show(typeOf(elim("ℕ", lvl(0))))}`);
console.log(`elim List {0, 0} :\n  ${show(typeOf(elim("List", lvl(0), lvl(0))))}`);

// Chapter 8's tree, whose field is a function.
addData({ name: "Tree", levels: [], params: [], indices: [], level: lvl(0), cons: [
  { name: "leaf", fields: [], targets: [] },
  { name: "node", fields: [["f", arrow(N, data("Tree"))]], targets: [] },
] });
console.log(`elim Tree {0} :\n  ${show(typeOf(elim("Tree", lvl(0))))}`);
