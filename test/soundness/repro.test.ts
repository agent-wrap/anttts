/**
 * The reproducers in repro/: each text, held to the verdict the rules give it.
 * A test whose fault is still open in src/kernel/ is skipped, with the fault named.
 */

import { describe, expect, test } from "bun:test";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { runTs } from "./fuzz/worker.ts";

const repro = (name: string): string => readFileSync(join(import.meta.dir, "repro", name), "utf8");
const STEPS = 20_000_000;

describe("reproducers", () => {
  // F1 (fixed in 42c3e64): faceKey in src/kernel/boundary.ts gave `x = 1` (x the first
  // dimension) and the diagonal `y = x` the same key "0=1", so a boundary with both faces
  // was refused as "the same face is given twice". AnTT accepts the text.
  test("F1: a diagonal face and an endpoint face are two faces", () => {
    const out = runTs(repro("DiagonalFaceKeyedAsAnEndpoint.core.antt"), STEPS);
    expect(out.v).toBe("accept");
  });

  test("F1 control: a face given twice is refused", () => {
    const src = `data S : Type 0 where
  pt : S
  sq : (x y : 𝕀) → S [x = 0 ↦ pt | x = 0 ↦ pt]
`;
    const out = runTs(src, STEPS);
    expect(out.v).toBe("reject");
    expect(out.kind).toBe("InvalidSignature");
  });
});
