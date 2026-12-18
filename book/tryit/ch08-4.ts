import { Type, lvl, attempt } from "./terms.ts";
import { addData } from "./kernel2.ts";

// A box that holds a type. Which universe can the box live in?
const box = (name: string, level: number) => () =>
  addData({ name, levels: [], params: [], indices: [], level: lvl(level), cons: [{ name: "put", fields: [["A", Type(0)]], targets: [] }] });

attempt("Box0 : Type 0", box("Box0", 0));
attempt("Box1 : Type 1", box("Box1", 1));
