/**
 * A fixture driver: checks one AnTT fixture in a fresh kernel and compares
 * the verdict with what the fixture's first lines expect.
 */
import { Kernel } from "../../src/kernel/kernel.ts";
import { normalForm } from "../../src/text/normal.ts";
import { Session } from "../../src/text/session.ts";

export type Expect =
  | { accept: true; nf: string | null }
  | { accept: false; kind: string; name: string | null };

/** What lines 1 and 2 expect, or null when line 1 is no header. */
export function header(src: string): Expect | null {
  const [first = "", second = ""] = src.split("\n").map((l) => l.trim());
  if (first === "-- expect: accept") {
    return { accept: true, nf: second.startsWith("-- nf:") ? second.slice(6).trim() : null };
  }
  const m = /^-- expect: reject \[(\w+)\]\s*(\S*)$/.exec(first);
  if (m === null) return null;
  return { accept: false, kind: m[1] ?? "", name: m[2] || null };
}

/** null when the fixture gives what it expects, else what went wrong. */
export function mismatch(src: string, sidecar = ""): string | null {
  const want = header(src);
  if (want === null) return "line 1 is no header";
  const kernel = new Kernel();
  const out = new Session(kernel).load(src);
  const e = out.error;
  const got = e === null ? "accepted" : `[${e.kind}] in ${e.definition ?? "-"}`;
  if (!want.accept) {
    const ok = e !== null && e.kind === want.kind && (want.name === null || e.definition === want.name);
    return ok ? null : `expected [${want.kind}] in ${want.name ?? "-"}, got ${got}`;
  }
  if (e !== null) return `expected accept, got ${got}`;
  if (out.admitted.length === 0) return "accepted, but nothing admitted";
  if (want.nf === null) return null;
  const nf = normalForm(kernel, want.nf);
  const text = nf.ok ? nf.text : `[${nf.kind}]`;
  return text.trimEnd() === sidecar.trimEnd() ? null : `normal form of ${want.nf} is ${text}`;
}

/** Prints ✓ or ✗ for one fixture. */
export function check(name: string, src: string, sidecar?: string): boolean {
  const m = mismatch(src, sidecar);
  console.log(m === null ? `✓ ${name}` : `✗ ${name}: ${m}`);
  return m === null;
}
