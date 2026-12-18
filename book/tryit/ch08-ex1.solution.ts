import { lvl, data, con, the, Refusal } from "./terms.ts";
import { addData, typeOf } from "./kernel2.ts";
import { N, num } from "./nat.ts";

// Binary trees with a number at each node. A node has three fields:
// a left tree, a number, and a right tree.
try {
  addData({
    name: "BTree", levels: [], params: [], indices: [], level: lvl(0),
    cons: [
      { name: "leaf", fields: [], targets: [] },
      { name: "node", fields: [["left", data("BTree")], ["key", N], ["right", data("BTree")]], targets: [] },
    ],
  });
  const leaf = con("BTree", "leaf");
  const t = con("BTree", "node", con("BTree", "node", leaf, num(1), leaf), num(2), leaf);
  typeOf(the(data("BTree"), t));
  console.log("✓ node (node leaf 1 leaf) 2 leaf : BTree");
} catch (err) {
  if (!(err instanceof Refusal)) throw err;
  console.log(`✗ ${err.message}`);
}
