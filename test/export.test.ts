/**
 * The export-format reader against AnTT's own vectors
 * (crates/antt-export/tests/vectors.txt and vectors.file.txt in the
 * reference repository at ANTT_REPO, default ../rattle/antt beside this
 * repository).
 */

import { describe, expect, test } from "bun:test";
import { existsSync, readFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { Cursor, FormatError, Writer } from "../src/export/bytes.ts";
import { termToRaw, ToTerm, Unsupported } from "../src/export/convert.ts";
import { NameTable, PART_MAGIC, readExport, readMessage } from "../src/export/file.ts";
import { readHexFile } from "../src/export/host.ts";
import { loadExport, loadExportBytes } from "../src/export/load.ts";
import { fromHex, sha256, toHex } from "../src/export/sha256.ts";
import { Interner, mk, TAG, writeRoot } from "../src/export/stream.ts";
import { elimType } from "../src/kernel/data.ts";
import { Kernel } from "../src/kernel/kernel.ts";
import { levelParam, levelOf } from "../src/kernel/level.ts";
import type { Term } from "../src/kernel/term.ts";
import { normalForm, readBack } from "../src/text/normal.ts";

const REPO = resolve(process.env["ANTT_REPO"] ?? join(import.meta.dir, "..", "..", "rattle", "antt"));
const VECTORS = join(REPO, "crates/antt-export/tests/vectors.txt");
const FILE = join(REPO, "crates/antt-export/tests/vectors.file.txt");
const haveVectors = existsSync(VECTORS) && existsSync(FILE);

const enc = new TextEncoder();

describe("SHA-256", () => {
  test("the FIPS 180-4 examples", () => {
    expect(toHex(sha256(new Uint8Array()))).toBe("e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
    expect(toHex(sha256(enc.encode("abc")))).toBe("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    expect(toHex(sha256(enc.encode("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")))).toBe(
      "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
    );
  });
});

interface Line {
  readonly name: string;
  readonly index: number;
  readonly digest: string;
  readonly message: Uint8Array;
}

function vectorLines(): Line[] {
  return readFileSync(VECTORS, "utf8")
    .split("\n")
    .filter((l) => l.length > 0)
    .map((l) => {
      const [name, index, digest, message] = l.split(" ");
      return { name: name!, index: Number(index), digest: digest!, message: fromHex(message!) };
    });
}

/** Where each item's parts stand in a file. */
function layout(bytes: Uint8Array): { name: string; messages: { digestAt: number; at: number; length: number }[]; besideAt: number; besideLength: number }[] {
  const c = new Cursor(bytes, "the file");
  c.str();
  c.str();
  c.str();
  c.u8();
  const count = c.u32();
  const out = [];
  for (let k = 0; k < count; k++) {
    const kind = c.u8();
    const name = c.str();
    c.u32();
    c.u8();
    const messages = [];
    for (let m = 0; m < (kind === 1 ? 2 : 1); m++) {
      const digestAt = c.offset;
      c.take(32, "digest");
      const length = c.u64();
      messages.push({ digestAt, at: c.offset, length });
      c.take(length, "message");
    }
    const besideLength = c.u64();
    const besideAt = c.offset;
    c.take(besideLength, "beside");
    out.push({ name, messages, besideAt, besideLength });
  }
  return out;
}

describe.skipIf(!haveVectors)("the vectors of crates/antt-export", () => {
  test("vectors.txt: each message hashes to its digest, decodes, and encodes back to its bytes", () => {
    const lines = vectorLines();
    expect(lines.length).toBe(13);
    const names = new NameTable();
    let arity = 0;
    lines.forEach((line, number) => {
      expect(toHex(sha256(line.message))).toBe(line.digest);
      const { message, backReferences } = readMessage(line.message, names, `${line.name} ${line.index}`, arity);
      if (line.name === "Vec") expect(backReferences).toBeGreaterThan(0);
      if (message.kind === "def iface") {
        arity = message.arity;
        names.add("def", line.name, { kind: "def", number, arity });
      } else if (message.kind === "record") {
        names.add("record", line.name, { kind: "record", number, arity: message.arity });
      } else if (message.kind === "data") {
        for (const s of message.sorts) names.add("sort", s.name, { kind: "data", number, arity: message.arity });
      }
    });
  });

  test("vectors.txt: the two messages taken apart in the document", () => {
    const [iface, body] = vectorLines();
    const names = new NameTable();
    const a = readMessage(iface!.message, names, "id 0").message;
    const b = readMessage(body!.message, names, "id 1", 1).message;
    if (a.kind !== "def iface" || b.kind !== "def body") throw new Error("not a definition's messages");
    expect(a.arity).toBe(1);
    // (A : Type (α + 1)) → A → A, and λ A x. x
    const type: Term = {
      tag: "Pi",
      name: "A",
      dom: { tag: "Type", level: levelOf(1, [{ param: 0, offset: 1 }]) },
      cod: { tag: "Pi", name: "x", dom: { tag: "Var", index: 0 }, cod: { tag: "Var", index: 1 } },
    };
    const lam: Term = { tag: "Lam", name: "A", body: { tag: "Lam", name: "x", body: { tag: "Var", index: 0 } } };
    const interner = new Interner();
    expect(interner.same(termToRaw(type), a.type)).toBe(true);
    expect(interner.same(termToRaw(lam), b.body)).toBe(true);
  });

  test("vectors.txt holds the same digests as the whole file", () => {
    const file = readExport(readHexFile(FILE));
    for (const line of vectorLines()) {
      const item = file.items.find((it) => it.name === line.name);
      expect(item?.digests[line.index]).toBe(line.digest);
    }
  });

  test("vectors.file.txt: read, and every root converts to a term and back to the same tree", () => {
    const file = readExport(readHexFile(FILE));
    expect(file.header).toEqual({ build: "a build", how: "a test", clean: true, count: 16 });
    expect(file.items.map((it) => it.name)).toEqual([
      "Prim.Fiber", "Prim.IsContr", "Prim.Equiv", "hcom:V", "coe:V/along", "coe:V/across", "hcom:composite",
      "id", "at1", "R", "ℕ", "pair", "first", "Vec", "S¹", "D",
    ]);
    expect(file.backReferences).toBeGreaterThan(0);
    const tt = new ToTerm();
    const interner = new Interner();
    let roots = 0;
    for (const it of file.items) {
      for (const m of it.messages) {
        const raws =
          m.kind === "def iface" ? [m.type]
          : m.kind === "def body" ? [m.body]
          : m.kind === "record" ? [m.formation, ...m.params.map((e) => e.type), ...m.fields.map((e) => e.type)]
          : m.kind === "data" ? [...m.sorts.flatMap((s) => [s.formation, s.elim]), ...m.cons.flatMap((c) => [c.ctorTy, c.ctorTm, c.iotaLhs, c.iotaRhs, ...c.faces.map((f) => f.term)])]
          : [];
        for (const r of raws) {
          expect(interner.same(termToRaw(tt.term(r)), r)).toBe(true);
          roots++;
        }
      }
    }
    expect(roots).toBeGreaterThan(60);
  });

  test("vectors.file.txt loads into the kernel, which derives AnTT's eliminators", () => {
    const kernel = new Kernel();
    const file = readExport(readHexFile(FILE));
    const result = loadExport(kernel, file);
    expect(result.error).toBeNull();
    expect(result.builtins).toEqual(["Prim.Fiber", "Prim.IsContr", "Prim.Equiv"]);
    expect(result.helpers).toEqual(["hcom:V", "coe:V/along", "coe:V/across", "hcom:composite"]);
    expect(result.admitted).toEqual(["id", "at1", "R", "ℕ", "pair", "first", "Vec", "S¹", "D"]);
    expect(normalForm(kernel, "first")).toEqual({ ok: true, text: "λ x. x" });
    expect(normalForm(kernel, "pair")).toEqual({ ok: true, text: "λ x x'. record {fst = x; snd = x'}" });
    // The eliminator types the kernel derives from the signature are AnTT's, as trees.
    const interner = new Interner();
    let sorts = 0;
    for (const it of file.items) {
      const m = it.messages[0];
      if (m?.kind !== "data") continue;
      for (const s of m.sorts) {
        const levels = Array.from({ length: m.arity + 1 }, (_, k) => levelParam(k));
        const mine = readBack(kernel.globals, 0, elimType(kernel.globals, s.name, levels));
        expect([s.name, interner.same(termToRaw(mine), s.elim)]).toEqual([s.name, true]);
        sorts++;
      }
    }
    expect(sorts).toBe(4);
  });

  test("a changed byte in a message is refused: it no longer hashes to its digest", () => {
    const bytes = readHexFile(FILE);
    const id = layout(bytes).find((it) => it.name === "id")!;
    const body = id.messages[1]!;
    bytes[body.at + body.length - 2]! ^= 1;
    const result = loadExportBytes(new Kernel(), bytes);
    expect(result.error?.kind).toBe("Format");
    expect(result.error?.message).toContain("does not hash to its digest");
  });

  test("a wrong body under its genuine digest passes the reader, and the kernel refuses it", () => {
    const bytes = readHexFile(FILE);
    const id = layout(bytes).find((it) => it.name === "id")!;
    const body = id.messages[1]!;
    const message = bytes.subarray(body.at, body.at + body.length);
    // λ A x. x becomes λ A x. A: the last Var's index, just before the END byte.
    expect(toHex(message.subarray(message.length - 6))).toBe("0100000000ff");
    message[message.length - 5] = 1;
    bytes.set(sha256(message), body.digestAt);
    const file = readExport(bytes);
    const kernel = new Kernel();
    const result = loadExport(kernel, file);
    expect(result.error).toMatchObject({ kind: "TypeMismatch", item: "id", number: 7 });
    expect(result.admitted).toEqual([]);
  });

  test("mentions that disagree with the streams are refused", () => {
    const bytes = readHexFile(FILE);
    const at1 = layout(bytes).find((it) => it.name === "at1")!;
    // at1's fields: no level names, one mention, item 7 (id); name item 0 instead.
    const beside = bytes.subarray(at1.besideAt, at1.besideAt + at1.besideLength);
    expect(toHex(beside)).toBe("000000000100000007000000");
    beside[8] = 0;
    expect(() => readExport(bytes)).toThrow(/mentions disagree/);
  });

  test("a part is refused, and so is a stream that is not canonical", () => {
    const w = new Writer();
    w.str(PART_MAGIC);
    expect(loadExportBytes(new Kernel(), w.result()).error?.message).toContain("a part");

    // λ x. x x, with the second x written again instead of as a back-reference.
    const m = new Writer();
    m.str("antt def body");
    m.raw(new Uint8Array([TAG.Lam, TAG.App, TAG.Var, 0, 0, 0, 0, TAG.Var, 0, 0, 0, 0, 255]));
    expect(() => readMessage(m.result(), new NameTable(), "x")).toThrow(/not canonical/);
    const canonical = new Writer();
    canonical.str("antt def body");
    writeRoot(canonical, mk(TAG.Lam, {}, [mk(TAG.App, {}, [mk(TAG.Var, { index: 0 }, []), mk(TAG.Var, { index: 0 }, [])])]));
    // Lam (ordinal 0), App (1), Var 0 (2), then a back-reference to ordinal 2.
    expect(toHex(canonical.result()).endsWith("070801000000000002000000ff")).toBe(true);
    expect(readMessage(canonical.result(), new NameTable(), "x").backReferences).toBe(1);
  });

  test("a native literal has no term in this kernel", () => {
    const lit = mk(TAG.Lit, { name: "nat", payload: new Uint8Array([2]) }, []);
    expect(() => new ToTerm().term(lit)).toThrow(Unsupported);
    expect(() => readMessage(new Uint8Array([1, 0, 0, 0, 0, 0, 0, 0, 0x61]), new NameTable(), "x")).toThrow(FormatError);
  });
});

// AnTT's standard library, exported by `antt-export -o FILE lib/src` in the reference repository.
const STD = process.env["ANTT_STD_EXPORT"];

describe.skipIf(STD === undefined || !existsSync(STD))("an export of AnTT's standard library (ANTT_STD_EXPORT)", () => {
  test("every item is admitted, and the axioms are the two that the file declares", () => {
    const file = readExport(new Uint8Array(readFileSync(STD ?? "")));
    const assumed = file.items.filter((it) => it.admission === 2).map((it) => it.name);
    expect(assumed).toEqual(["Prim.Axiom.lem", "Prim.Axiom.ac"]);
    const result = loadExport(new Kernel(), file);
    expect(result.error).toBeNull();
    expect(result.builtins.length + result.helpers.length + result.admitted.length).toBe(file.items.length);
  }, 300_000);
});
