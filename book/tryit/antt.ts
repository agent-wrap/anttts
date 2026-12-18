/**
 * The real kernel, the one in src/, through its text interface: core
 * text in, a verdict and normal forms out. Each `Antt` is a fresh kernel.
 */
import { Kernel } from "../../src/kernel/kernel.ts";
import { normalForm } from "../../src/text/normal.ts";
import { Session } from "../../src/text/session.ts";

export class Antt {
  private readonly session = new Session(new Kernel());

  /** Loads core text and prints what the kernel admitted, then its refusal if there is one. */
  load(src: string): boolean {
    const out = this.session.load(src);
    if (out.admitted.length > 0) console.log(`admitted: ${out.admitted.join(", ")}`);
    if (out.error === null) return true;
    const { kind, message, definition } = out.error;
    console.log(`refused${definition === null ? "" : ` ${definition}`}: ${kind}`);
    console.log(`  ${message.startsWith(`${kind}: `) ? message.slice(kind.length + 2) : message}`);
    return false;
  }

  /** Loads core text and prints nothing: "admitted", or the kind of the refusal. */
  verdict(src: string): string {
    return this.session.load(src).error?.kind ?? "admitted";
  }

  /** The normal form of an admitted definition as text, printing nothing. */
  normal(name: string): string {
    const r = normalForm(this.session.kernel, name);
    return r.ok ? r.text : r.kind;
  }

  /** Prints the normal form of an admitted definition. */
  nf(name: string): void {
    const r = normalForm(this.session.kernel, name);
    console.log(r.ok ? `${name} ⇝ ${r.text}` : `${name}: ${r.kind}, ${r.message}`);
  }
}
