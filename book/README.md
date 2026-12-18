# How to build a cubical proof checker if you already are familiar with TypeScript

When software is formally verified, something checked the proof. In
AnTT that something is the kernel: a small pure function that takes a
proof and answers yes or no. This book builds one in TypeScript, a
piece at a time, the way AnTT's is built.

If you can write a discriminated union and a `switch` over its `kind`,
you can follow it. No logic or type theory is assumed.

**Everything runs in your browser.** Each code block on this site is
an editor with a Run button. The chapters ask you to predict an output
before you run it, to break the checker and watch what gets through,
and to fill in small gaps. Nothing is sent anywhere, and there is
nothing to install.

Chapters 1 to 13 and 15 to 17 are ready. Chapters 1 to 10 build a
kernel for ordinary type theory, from three kinds of node to a
verified program. Chapters 11 to 13 add the interval, paths, `coe` and
`hcom`. Chapter 15 runs higher inductive types on AnTT's kernel
written in TypeScript. Chapter 16 breaks the kernel on purpose, and
chapter 17 is a map of what AnTT adds. The chapters on univalence and
a run against AnTT's own test files are being written.
Start with [Chapter 1](ch01.md), and keep the
[notation card](NOTATION.md) open while you read.
