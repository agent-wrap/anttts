/**
 * Generate book/SUMMARY.md, mdBook's table of contents, from the chapters
 * themselves: the H1 of each book/chNN.md, in order, with the preface and
 * the generated notation card around them.
 *
 * Generated rather than hand-kept because mdBook treats SUMMARY.md as the
 * truth: a stale entry after a chapter is renamed would make the site
 * build a stub page (or, with create-missing on, create a file in the
 * source tree). scripts/book-gates.ts checks the file is fresh.
 */
import { existsSync, readFileSync, writeFileSync } from "node:fs";

/** Chapters that are planned and held back: their numbers may be missing
 *  while later chapters exist. The gates fail once a held chapter is
 *  written, so that it is taken out of this set. */
export const HELD_CHAPTERS = new Set<number>([14, 15]);

const chapterFile = (n: number): string => `ch${String(n).padStart(2, "0")}.md`;

export function generateSummary(): string {
  const lines = ["# Summary", "", "[How to build a cubical proof checker](README.md)", "", "---", ""];
  for (let n = 1; existsSync(`book/${chapterFile(n)}`) || HELD_CHAPTERS.has(n); n++) {
    const file = chapterFile(n);
    if (!existsSync(`book/${file}`)) continue;
    const h1 = /^# (.+)$/m.exec(readFileSync(`book/${file}`, "utf8"));
    if (h1 === null) throw new Error(`book/${file} has no H1`);
    lines.push(`- [${h1[1] ?? ""}](${file})`);
  }
  // Bare links after the separator are mdBook "suffix chapters": listed, not numbered.
  lines.push("", "---", "", "[Notation card](NOTATION.md)", "");
  return lines.join("\n");
}

if (import.meta.main) {
  writeFileSync("book/SUMMARY.md", generateSummary());
  console.log("wrote book/SUMMARY.md");
}
