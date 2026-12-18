import { c, v, i0, i1, eq, PLam, Path, split, attempt } from "./terms4.ts";
import { rules, addDef, normalize } from "./kernel4.ts";
import { Bool, Empty, tt, ff, transport } from "./forge.ts";

// true at i = 0, false at i = 1, and nothing in between.
const i = v("i");
const bad = PLam("i", split([eq(i, i0), tt], [eq(i, i1), ff]));
attempt("bad, rule on", () => addDef("bad", Path(Bool, tt, ff), bad));

rules.cover = false;
attempt("bad, rule off", () => addDef("bad", Path(Bool, tt, ff), bad));
const bottom = transport(c("bad"));
attempt("bottom", () => addDef("bottom", Empty, bottom));
attempt("its value", () => normalize(bottom));
