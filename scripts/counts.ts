/**
 * The sizes of the kernel and the readers, as `bun run trusted-lines`
 * prints them for the last commit.
 *
 * A chapter or the README writes a size as
 *
 *   <!-- count: kernel -->4,547<!-- /count -->
 *
 * and scripts/book-sync.ts fills in the number, so the book cannot carry
 * a stale one: the gates fail when a number differs from its regeneration.
 * The keys are `kernel`, `kernel-files`, `text` and `export`.
 *
 * The count is of HEAD, not of the working tree, so uncommitted work in
 * src/ does not reach the book. After a commit that changes src/, run
 * the sync again.
 */
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

let cached: Map<string, string> | undefined;

/** Parse the output of test/trusted-lines.ts into the four sizes. */
export function parseTrustedLines(out: string): Map<string, string> {
  const totals = [...out.matchAll(/^\s*total\s+(\d+) code lines/gm)].map((m) => Number(m[1]));
  const kernelFiles = out.split("\n").filter((l) => /^\s+src\/kernel\/\S+\.ts\s+\d+ code lines/.test(l)).length;
  if (totals.length !== 3 || kernelFiles === 0) throw new Error(`unexpected output of test/trusted-lines.ts:\n${out.slice(0, 400)}`);
  const fmt = (n: number): string => n.toLocaleString("en-US");
  return new Map([
    ["kernel", fmt(totals[0] ?? 0)],
    ["kernel-files", String(kernelFiles)],
    ["text", fmt(totals[1] ?? 0)],
    ["export", fmt(totals[2] ?? 0)],
  ]);
}

/** The sizes at HEAD: src/ and the counter are taken from git into a temporary folder. */
export function counts(): Map<string, string> {
  if (cached !== undefined) return cached;
  const dir = mkdtempSync(join(tmpdir(), "anttts-counts-"));
  try {
    const archive = spawnSync("sh", ["-c", `git archive HEAD src test/trusted-lines.ts | tar -x -C "${dir}"`], { encoding: "utf8" });
    if (archive.status !== 0) throw new Error(`git archive failed: ${archive.stderr.slice(0, 300)}`);
    const r = spawnSync("bun", [join(dir, "test/trusted-lines.ts")], { encoding: "utf8" });
    if (r.status !== 0) throw new Error(`test/trusted-lines.ts exited ${r.status}: ${(r.stderr || r.stdout).slice(0, 300)}`);
    cached = parseTrustedLines(r.stdout);
    return cached;
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

const COUNT = /<!-- count: ([a-z-]+) -->[^<]*<!-- \/count -->/g;

/** Fill in every count marker of a text. */
export function fillCounts(text: string): string {
  if (!text.includes("<!-- count: ")) return text;
  const sizes = counts();
  return text.replace(COUNT, (_all, key: string) => {
    const n = sizes.get(key);
    if (n === undefined) throw new Error(`unknown count "${key}" (known: ${[...sizes.keys()].join(", ")})`);
    return `<!-- count: ${key} -->${n}<!-- /count -->`;
  });
}
