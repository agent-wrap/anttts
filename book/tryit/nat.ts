// The natural numbers, declared once for chapters 8 to 10.

import { type Term, lvl, data, con } from "./terms.ts";
import { addData } from "./kernel2.ts";

addData({
  name: "ℕ",
  levels: [],
  params: [],
  indices: [],
  level: lvl(0),
  cons: [
    { name: "zero", fields: [], targets: [] },
    { name: "suc", fields: [["n", data("ℕ")]], targets: [] },
  ],
});

export const N = data("ℕ");
export const zero = con("ℕ", "zero");
export const suc = (n: Term): Term => con("ℕ", "suc", n);

// The numeral n, as suc (suc … zero).
export const num = (n: number): Term => (n === 0 ? zero : suc(num(n - 1)));

// Read a numeral back as a number, for printing. null if it is not one.
export function toNumber(t: Term): number | null {
  if (t.tag !== "con" || t.sort !== "ℕ") return null;
  if (t.con === "zero") return 0;
  const inner = t.args[0] === undefined ? null : toNumber(t.args[0]);
  return inner === null ? null : inner + 1;
}
