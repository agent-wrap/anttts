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

  // F3 (fixed in 515a672): η at a V type or a composite compares the values again under a face
  // where the type computes; apply, proj and extApp in eval.ts only forced a value, so a vin or a
  // box made at the generic dimension was not computed there and the kernel threw an Internal error.
  for (const name of ["VinComparedUnderItsFaceProjected", "VinComparedUnderItsFaceApplied", "BoxComparedUnderItsTubeApplied"]) {
    test(`F3: ${name} is accepted`, () => {
      const out = runTs(repro(`${name}.core.antt`), STEPS);
      expect(out.v).toBe("accept");
    });
  }

  // F2 (fixed in e905fa8, a speed gap and not a wrong yes): AnTT refuses this text in about 40 ms;
  // this kernel reached its step limit (also at 200,000,000 steps) before it found the mismatch.
  test("F2: two different Church numerals are never accepted as equal", () => {
    const out = runTs(repro("ChurchThousandAgainstTenThousand.core.antt"), STEPS);
    expect(out.v).not.toBe("accept");
  });

  test("F2: two different Church numerals are refused with TypeMismatch", () => {
    const out = runTs(repro("ChurchThousandAgainstTenThousand.core.antt"), STEPS);
    expect(out.v).toBe("reject");
    expect(out.kind).toBe("TypeMismatch");
  });

  // F5 (fixed: a tube of coeExt now reads the boundary of the line at y as a system, by the face
  // that holds, as AnTT's `bdry`): coeExt in src/kernel/kan.ts took the face of tube k from the line at r but its
  // body from face k of the line at y, by position. conv.ts (case "HCom") runs the bodies under
  // the tube face, where the line can be another spelling of the type (faces reordered or joined),
  // so a tube got the body of another face. AnTT refuses the first text and accepts the others.
  test("F5: a coercion along a reordered extension line is not equal to a different one", () => {
    const out = runTs(repro("ACoercionAlongAReorderedExtensionLine.core.antt"), STEPS);
    expect(out.v).toBe("reject");
    expect(out.kind).toBe("BoundaryMismatch");
  });

  for (const name of ["ACoercionAlongAReorderedExtensionLineTwin", "ACoercionAlongASplitExtensionLine"]) {
    test(`F5: ${name} is accepted`, () => {
      const out = runTs(repro(`${name}.core.antt`), STEPS);
      expect(out.v).toBe("accept");
    });
  }

  // F5, the strongest form: a closed proof of Empty (no parameters, no axioms). AnTT refuses
  // `retype` with TypeMismatch and accepts the twin, which has everything before it.
  test("F5: a closed proof of Empty through a reordered extension line is refused", () => {
    const out = runTs(repro("TrueIsFalseByAReorderedExtensionLine.core.antt"), STEPS);
    expect(out.v).toBe("reject");
    expect(out.kind).toBe("TypeMismatch");
  });

  test("F5: TrueIsFalseByAReorderedExtensionLineTwin is accepted", () => {
    const out = runTs(repro("TrueIsFalseByAReorderedExtensionLineTwin.core.antt"), STEPS);
    expect(out.v).toBe("accept");
  });
});
