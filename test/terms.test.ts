/**
 * Term conformance against AnTT (test/terms.ts, test/grammar.ts). Each part
 * runs where its input is found and is skipped elsewhere:
 * ANTT_STD_EXPORT for the standard library's export; the checkout at
 * ANTT_REPO (default ../rattle/antt) for the grammar, and its built
 * antt-export (ANTT_EXPORT_BIN) for the fixtures. The fixtures' first run
 * exports about 1,700 texts (some minutes); later runs read the cache.
 */

import { describe, expect, test } from "bun:test";
import { existsSync, readFileSync } from "node:fs";
import { grammarCheck, grammarSources } from "./grammar.ts";
import { ANTT_EXPORT_BIN, ANTT_REPO, fixtureDigests, stdRoundTrip } from "./terms.ts";

const STD = process.env["ANTT_STD_EXPORT"];

describe.skipIf(STD === undefined)("terms: an export of AnTT's standard library (ANTT_STD_EXPORT)", () => {
  test("every message, its roots made into the kernel's terms and encoded back, hashes to AnTT's digest", () => {
    const r = stdRoundTrip(new Uint8Array(readFileSync(STD!)));
    expect(r.mismatches).toEqual([]);
    expect(r.messages).toBeGreaterThan(0);
    expect(r.dataMessages).toBeGreaterThan(0);
  }, 120_000);
});

describe.skipIf(!existsSync(ANTT_EXPORT_BIN) || !existsSync(`${ANTT_REPO}/fixtures`))("terms: AnTT's fixtures, exported by antt-export", () => {
  test("the reader's terms of each fixture hash to the digests of AnTT's export of the same text", () => {
    const r = fixtureDigests();
    expect(r.mismatches).toEqual([]);
    expect(r.exported.accept).toBeGreaterThan(1000);
    expect(r.exported.reject).toBeGreaterThan(0);
    expect(r.equal).toBe(r.messages);
  }, 900_000);
});

describe.skipIf(!grammarSources())("terms: AnTT's term grammar", () => {
  test("nodes, children, binders, wire tags and the classes of places agree with AnTT's sources", () => {
    const r = grammarCheck();
    expect(r.mismatches).toEqual([]);
    expect(r.nodes).toBeGreaterThan(40);
    expect(r.places).toBeGreaterThan(60);
  });
});
