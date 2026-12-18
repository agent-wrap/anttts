// Lists, declared once for chapters 9 and 10.

import { type Term, type Level, Type, lv, v, app, data, con } from "./terms.ts";
import { addData } from "./kernel2.ts";

addData({
  name: "List",
  levels: ["α"],
  params: [["A", Type(lv("α"))]],
  indices: [],
  level: lv("α"),
  cons: [
    { name: "nil", fields: [], targets: [] },
    { name: "cons", fields: [["head", v("A")], ["tail", app(data("List", lv("α")), v("A"))]], targets: [] },
  ],
});

export const List = (level: Level, A: Term): Term => app(data("List", level), A);
export const nil = con("List", "nil");
export const cons = (head: Term, tail: Term): Term => con("List", "cons", head, tail);
export const list = (...items: Term[]): Term => items.reduceRight((tail, head) => cons(head, tail), nil);
