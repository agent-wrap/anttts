import { c, PLam, Path, attempt } from "./terms4.ts";
import { rules, addDef, normalize } from "./kernel4.ts";
import { Bool, Empty, tt, ff, transport } from "./forge.ts";

// A "path" from true to false that stays at true.
const bad = PLam("i", tt);
attempt("bad, rule on", () => addDef("bad", Path(Bool, tt, ff), bad));

rules.boundary = false;
attempt("bad, rule off", () => addDef("bad", Path(Bool, tt, ff), bad));
const bottom = transport(c("bad"));
attempt("bottom", () => addDef("bottom", Empty, bottom));
attempt("its value", () => normalize(bottom));
