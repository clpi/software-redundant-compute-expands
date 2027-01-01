# Wide circuits from Idol source (round 2)

Round 1 (`..`) circuitized finite-domain functions from black-box tables. That stops at about
16 input bits. This round derives circuits of any width straight from the Idol source and proves
them equal to what the compiler emits, so a 32-bit rotate or a 4 x 32-bit MD5 round function is
in scope.

| face | what it is | file |
|---|---|---|
| store | one append-only and-inverter graph (AIG) with 64-bit two's-complement word ops | `aig.py` |
| route A | Idol source evaluated straight into the store (partial evaluator, no compiler) | `idolsym.py` |
| route B | the compiler's C, through `clang -O2`, LLVM IR evaluated into the same store | `llsym.py` |
| proof | A == B on the declared domain: SAT miter, UNSAT (CaDiCaL 1.5.3 via python-sat) | `wide.py` |
| route C | the compiled binary on boundary and random inputs, against A, B and the swept store | `wide.py` |
| sweep | SAT sweeping into one shared store, counterexample-guided, incremental | `sweep.py` |
| precedence | Idol's operator table checked against Python's on the real compiler | `prec.py` |
| floor | ABC's six strongest scripts per circuit, each result re-proved by our own SAT miter; the union of the per-function bests composed into one store, then ABC again | `floor.py` |
| route A in Idol | the source-to-circuit evaluator written in Idol (store, word ops, lexer, parser, partial evaluator, AIGER output); every circuit it prints is proved equal to route A's | `circuit.id`, `native.py` |
| re-proof | the committed floor circuits (`floor/`) proved equal to this run's circuits, deterministically | `verify.py` |

Every function's arguments sit on a shared input bus (argument i is word `a<i>`), so the same
logic in two libraries is one node. `md5.turn` and `sha1.turn` are the same literal.

## Results (idol-lib 4ff0c5d, compiler bf96bd3)

13 functions: md5 turn, band, shift, slot, pick; sha1 turn, band, step; sha256 turn; crc32 tick;
qoi wrap, dist, slot.

- Proved: 12 of 13 equal to the compiler's output on their domains (4 structurally, 8 by UNSAT).
  After sweeping, route A and route B land on the same store literal for all 12, which is equality
  on every input, not only the domain. crc32 tick is checked only by route C: it reads a table the
  program builds at run time, which clang's view cannot see.
- Binary: 2,600 points, 0 mismatches for route A, route B and the swept store.
- Store: 5,734 ANDs as derived, 5,152 if each function is swept alone, 3,771 in the shared store.
- Incremental: adding the 13 functions one at a time costs 1,619 SAT calls. Rebuilding the store
  from scratch after each addition costs 10,180 (6.3x). The incremental store and the last
  scratch store have the same outputs, the same AND count and the same SAT-call count, by
  construction (nothing is removed or renumbered).
- Controls: 5 planted faults (route A floor modulo, a shared shift, a sweep that trusts
  signatures, a table read off by one, route B ignoring phi edges); each is caught.

## The floor (ABC, berkeley-abc/abc f293270)

ABC is the standard tool for shrinking circuits like these. Each circuit went through six ABC
scripts (resyn2 x3; dc2 + compress2rs x3; &syn4 + &dc2 + compress2rs; fraig + dc2 + compress2rs x2;
&deepsyn 30 s; compress2rs + &deepsyn 30 s + compress2rs). Every result was proved equal to the
original by our own SAT miter before it could count, and the smallest proved circuit is kept, so
the floor can only match or beat both ABC and ours.

| circuit | ours | ABC best | floor |
|---|---|---|---|
| md5.turn, sha1.turn, sha256.turn | 848 | 506-512 | 502 |
| md5.band | 771 | 493 | 472 |
| sha1.band | 625 | 424 | 424 |
| md5.pick | 291 | 228 | 228 |
| qoi.slot | 329 | 213 | 200 |
| crc32.tick | 452 | 198 | 198 |
| md5.slot | 81 | 29 | 29 |
| md5.shift | 45 | 19 | 19 |
| sha1.step | 20 | 14 | 14 |
| qoi.wrap, qoi.dist | 0 | 0 | 0 |
| shared store (all 13) | 3,771 | 3,039 | **2,434** |

ABC beats our sweep on every circuit that has logic in it. The shared store is where composition
wins: each function takes the smallest proved circuit of any function equal to it (md5.turn and
sha1.turn are one function), the 13 bests are swept into one store with sharing (2,588 ANDs), and
ABC runs once more on that (2,469). A polish pass then reruns &deepsyn with three more seeds on
every floor circuit, recomposes and polishes the shared store, keeping only proved improvements
(2,434; three rotates are now one 502-AND circuit). That is 20% below ABC's best on the whole
store and 35% below ours. All of it is proved equal to the circuits derived from the Idol source.
The floor columns are "ABC best" from the first pass and "floor" after the polish.

`run.sh` re-proves the committed floor circuits on every run (deterministic). Regenerating them
(`ABC=/path/to/abc ./run.sh`) uses &deepsyn under a time limit, so a regenerated floor can differ;
it is only ever kept if proved.

## Route A in Idol (circuit.id)

`circuit.id` is the source-to-circuit step written in SPEC Idol (idol-compiler SPEC.md): the
hash-consed AND store, the 64-bit word operations, a lexer and precedence parser for the Idol
subset, the partial evaluator (concrete values fold, symbolic ones become circuit words, constant
tables become mux trees) and the AIGER writer, in 367 lines. `native.py` compiles it with the
native compiler built from clpi/idol-compiler 065b482, runs it on each library file and proves
every printed circuit equal, by SAT, to the Python route's. All 13 are proved equal, with the same
AND count as the Python route on every one. A planted fault (the adder's carry dropped) is caught.
Python only drives the runs and checks; the derivation is Idol's.

How it is written, because the compiler and SPEC leave no other way today:

- There are no lists or tables. Every table (the AND store, the hash of AND pairs, the values,
  the program's tokens and lines, the environment, the evaluated program's tables) is a function
  from a key to a number. `put old key value` is the function that answers `value` at `key` and
  asks `old` everywhere else; a missing key answers -1.
- There are no control words. A choice is `condition:bool.elim no,yes`, and a loop is recursion.
- The compiler cannot yet choose between two functions, so every step that grows a table runs in
  continuation-passing form: it takes the table and a continuation and calls the continuation with
  the grown table and its result. The run therefore needs an unlimited stack (`ulimit -s unlimited`,
  set by native.py); at most about 60 s and a few hundred MB, for crc32's table build.
- SPEC has no bitwise operators, so literal negation is arithmetic (`a + 1 - 2 * (a % 2)`) and
  concrete and, or, exclusive or and shifts go bit by bit with `//` and `%`.
- Text cannot be captured in a stored partial application yet, so the lexer passes the source as
  a plain argument and turns it into the token table before anything else runs.
- Every name is one word (`conjoin`, `disjoin`, `differ`, `choose` for the AND, OR, XOR and mux of
  literals). `spec_check.py` checks the surface rules: four-space indent, no `{ } [ ] ; @`, no
  control words, no adjacent calls or empty parentheses, lowercase-letter names.

Compiler limits met on the way (065b482, all worked around above): choosing between two function
values refuses ("a residual result takes its declared telescope descriptor"); text, list and table
coordinates cannot be captured in a stored partial application; a list from `items` cannot be
written through a parameter or built from a range; `(0 < 1 and 0) or 5` gives 5, so `and`/`or`
cannot choose a value that may be 0 (`bool.elim` is used instead); a definition named `global`
refuses; continuation calls are not tail calls, so deep runs need the larger stack.

The idol-lib sources that the evaluator reads are still legacy Idol (`if`, `while`, `[ ]`,
bitwise operators), so the evaluator's lexer and parser accept that surface as data.

## Open

- Domain don't-cares: inferred to give nothing here, not measured. Every 32-bit value already
  enters as 32 input bits (the high bits are constants), and the only free inputs are sha1's
  j = 80..127, where the program's own completion (the last branch, as for j = 60..79) is already
  the cheap one. Functions with real free space would need a domain-aware sweep.
- The floor is ABC's AND count. Mapped area or delay (LUTs, a cell library) is not measured.
- Found on the way: `print(~5 + 1)` prints 4294967291 instead of -5. The compiler types the
  constant expression as a C `int` and prints it with `%lld`. A typed function returns -5.

## Rerun

```
IL=/path/to/idol-lib IDOL=/path/to/idol IDOLC=/path/to/idol-compiler-driver ./run.sh
```

Needs python-sat (`pip install python-sat`), clang (18.1.3 used) and cc. ABC is only needed to regenerate the floor. Two runs give
byte-identical receipts (`receipts/SHA256SUMS`).
