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

## Open

- The state-of-the-art floor is UNMEASURED. ABC (the standard tool for this) could not be built
  in this session; until its best scripts run on the same AIGs, no claim is made that these
  circuits are small. A variable 32-bit rotate here is 848 ANDs; a plain mux barrel shifter is
  about 480, so there is known slack.
- The sweep uses no don't-cares from the declared domains. A domain-aware sweep would shrink the
  rotates and the comparisons further.
- Route A is Python. The Idol-native version (the evaluator written in Idol) is not done.
- Found on the way: `print(~5 + 1)` prints 4294967291 instead of -5. The compiler types the
  constant expression as a C `int` and prints it with `%lld`. A typed function returns -5.

## Rerun

```
IL=/path/to/idol-lib IDOL=/path/to/idol ./run.sh
```

Needs python-sat (`pip install python-sat`), clang (18.1.3 used) and cc. Two runs give
byte-identical receipts (`receipts/SHA256SUMS`).
