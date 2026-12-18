import { c, v, i0, i1, eq, PLam, Path, hcom, attempt } from "./terms4.ts";
import { rules, addDef, normalize } from "./kernel4.ts";
import { Bool, Empty, tt, ff, transport } from "./forge.ts";

// A square whose left tube stays at true and whose right tube jumps
// to false, from a cap of true.
const i = v("i");
const bad = PLam("i", hcom(i0, i1, Bool, [[eq(i, i0), "_", tt], [eq(i, i1), "_", ff]], tt));
attempt("bad, rule on", () => addDef("bad", Path(Bool, tt, ff), bad));

rules.cap = false;
attempt("bad, rule off", () => addDef("bad", Path(Bool, tt, ff), bad));
const bottom = transport(c("bad"));
attempt("bottom", () => addDef("bottom", Empty, bottom));
attempt("its value", () => normalize(bottom));
