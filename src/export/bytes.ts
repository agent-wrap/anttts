/**
 * The primitives of the export format (docs/export-format.md §1): a cursor
 * that reads them and refuses anything short or malformed, and a writer.
 */

import type { Level, LevelTerm } from "../kernel/level.ts";

/** The file or a message is not what the format says. */
export class FormatError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "FormatError";
  }
}

export function refuse(message: string): never {
  throw new FormatError(message);
}

const utf8 = new TextDecoder("utf-8", { fatal: true });
const utf8Out = new TextEncoder();

export class Cursor {
  readonly bytes: Uint8Array;
  readonly what: string;
  private at = 0;
  private readonly view: DataView;

  constructor(bytes: Uint8Array, what: string) {
    this.bytes = bytes;
    this.what = what;
    this.view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  }

  get offset(): number {
    return this.at;
  }

  get done(): boolean {
    return this.at === this.bytes.length;
  }

  private need(n: number, what: string): void {
    if (this.at + n > this.bytes.length) refuse(`${this.what}: it ends inside ${what} at byte ${this.at}`);
  }

  u8(what = "a byte"): number {
    this.need(1, what);
    return this.bytes[this.at++]!;
  }

  u32(what = "a u32"): number {
    this.need(4, what);
    const n = this.view.getUint32(this.at, true);
    this.at += 4;
    return n;
  }

  /** A u64 that must fit in a JavaScript number exactly. */
  u64(what = "a u64"): number {
    this.need(8, what);
    const lo = this.view.getUint32(this.at, true);
    const hi = this.view.getUint32(this.at + 4, true);
    this.at += 8;
    if (hi >= 2 ** 21) refuse(`${this.what}: ${what} at byte ${this.at - 8} is too large`);
    return hi * 2 ** 32 + lo;
  }

  take(n: number, what: string): Uint8Array {
    this.need(n, what);
    const out = this.bytes.subarray(this.at, this.at + n);
    this.at += n;
    return out;
  }

  /** u64 length, then the bytes. */
  bytesField(what = "a byte string"): Uint8Array {
    return this.take(this.u64(`the length of ${what}`), what);
  }

  /** u64 length, then UTF-8. */
  str(what = "a string"): string {
    const raw = this.bytesField(what);
    try {
      return utf8.decode(raw);
    } catch {
      return refuse(`${this.what}: ${what} is not UTF-8`);
    }
  }

  /** A level in saturated normal form; parameters must be below `bound`. */
  level(bound: number, what = "a level"): Level {
    const base = this.u64(`the constant of ${what}`);
    const count = this.u32(`the count of ${what}`);
    const terms: LevelTerm[] = [];
    for (let k = 0; k < count; k++) {
      const param = this.u32(`a parameter of ${what}`);
      const offset = this.u64(`an offset of ${what}`);
      const last = terms[terms.length - 1];
      if (last !== undefined && param <= last.param) refuse(`${this.what}: ${what}: the parameters are not strictly increasing`);
      if (param >= bound) refuse(`${this.what}: ${what} names level parameter ${param}, but only ${bound} are in scope`);
      if (offset > base) refuse(`${this.what}: ${what} is not saturated (offset ${offset} above constant ${base})`);
      terms.push({ param, offset });
    }
    return { base, terms };
  }

  end(): void {
    if (!this.done) refuse(`${this.what}: ${this.bytes.length - this.at} bytes are left over at byte ${this.at}`);
  }
}

export class Writer {
  private buf = new Uint8Array(256);
  private at = 0;

  private room(n: number): void {
    if (this.at + n <= this.buf.length) return;
    let size = this.buf.length * 2;
    while (size < this.at + n) size *= 2;
    const next = new Uint8Array(size);
    next.set(this.buf.subarray(0, this.at));
    this.buf = next;
  }

  u8(n: number): void {
    this.room(1);
    this.buf[this.at++] = n;
  }

  u32(n: number): void {
    this.room(4);
    new DataView(this.buf.buffer).setUint32(this.at, n, true);
    this.at += 4;
  }

  u64(n: number): void {
    this.room(8);
    const view = new DataView(this.buf.buffer);
    view.setUint32(this.at, n % 2 ** 32, true);
    view.setUint32(this.at + 4, Math.floor(n / 2 ** 32), true);
    this.at += 8;
  }

  raw(bytes: Uint8Array): void {
    this.room(bytes.length);
    this.buf.set(bytes, this.at);
    this.at += bytes.length;
  }

  bytesField(bytes: Uint8Array): void {
    this.u64(bytes.length);
    this.raw(bytes);
  }

  str(s: string): void {
    this.bytesField(utf8Out.encode(s));
  }

  level(l: Level): void {
    this.u64(l.base);
    this.u32(l.terms.length);
    for (const t of l.terms) {
      this.u32(t.param);
      this.u64(t.offset);
    }
  }

  result(): Uint8Array {
    return this.buf.slice(0, this.at);
  }
}
