/**
 * The mutator of the differential fuzzer: it repeats from a seed, and each
 * mutant changes the text. The differential run itself needs AnTT's binary:
 * `bun run soundness:fuzz` (see test/soundness/README.md).
 */

import { describe, expect, test } from "bun:test";
import { existsSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { mutants, OPS } from "./mutate.ts";

const ROOT = process.env["ANTT_FIXTURES"] ?? join(import.meta.dir, "../../../../rattle/antt/fixtures");
const SAMPLE = `${ROOT}/accept/hits/CheckableArgumentThroughTwoEarlierFaces.core.antt`;

describe.skipIf(!existsSync(SAMPLE))("the mutator", () => {
  const src = existsSync(SAMPLE) ? readFileSync(SAMPLE, "utf8") : "";

  test("the same seed gives the same mutants", () => {
    expect(mutants(src, 7, 30).map((m) => m.text)).toEqual(mutants(src, 7, 30).map((m) => m.text));
  });

  test("each mutant differs from the text and from the others, and keeps the header", () => {
    const ms = mutants(src, 11, 40);
    expect(ms.length).toBe(40);
    expect(new Set(ms.map((m) => m.text)).size).toBe(40);
    for (const m of ms) {
      expect(m.text).not.toBe(src);
      expect(m.text.split("\n")[0]).toBe("-- expect: accept");
    }
  });

  test("every operation can fire on this text", () => {
    const seen = new Set(mutants(src, 3, 400).map((m) => m.op));
    for (const op of OPS) if (op !== "mark") expect(seen.has(op)).toBe(true);
  });
});
