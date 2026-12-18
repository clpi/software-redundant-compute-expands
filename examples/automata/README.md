# Auto-circuitization and incremental automata synthesis on one store

idol-lib functions become circuits, idol-lib string checks become finite automata, the automata become circuits too, and everything is appended to one store that every admission reuses. Rerun: `IL=<idol-lib at 4ff0c5d> IDOL=<idol built from clpi/idol bf96bd3> LEAN=<lean 4.19.0> ./run.sh` (about 3 minutes on 4 cores).

## What each face denotes, and how equivalence to the source is checked

| face | a node denotes | source of truth | equivalence check | strength |
|---|---|---|---|---|
| circuit | a reduced, ordered, hash-consed decision node (mux) over input bits; a function's output bit is one root | the compiled Idol function, run by the pinned compiler (C route) on every point of a declared finite domain | every domain point evaluated on the circuit by an independent evaluator and compared with the Idol run | exhaustive over the declared domain; nothing claimed outside it |
| automaton | a residual language over bytes: a state of the one minimal automaton shared by all admitted languages | the compiled Idol predicate (a real idol-lib function applied to the byte string) | learned with membership queries; then compared word by word on a declared finite family, plus a bounded conformance suite | exhaustive on each family; outside it bounded (premise below) |
| circuit of an automaton | the next-state function over (byte, state) and the accept bit, as circuit roots in the same store | the learned automaton's finite table | exhaustive over every (state, byte) | exhaustive, relative to the learned automaton |
| composition | `product(op, x, y)` for op in and, or, diff, xor, memoized by (op, x, y) | both operands' Idol predicates | the composed automaton vs the two Idol predicates combined, on a fresh suite | bounded |

All records go to one append-only log (`receipts/hypergraph.jsonl`): `leaf`/`mux` edges (color `circuit`, level `bit`), `state` edges (color `automaton`, level `byte`; each lists contiguous byte ranges covering 0..255 with their successor, so every automaton can be rebuilt exactly from the log, which `run.sh` does), `denotes` edges from an idol-lib function or check to its node (color says how it was checked), and `product` hyperedges `(op, of: [x, y]) -> node` with an `empty` flag. Node ids are content names (sha256 of structure), so the same function reached twice is the same node. `run.sh` checks every reference in the log resolves and that every automaton appears on both faces.

## Proved (Lean 4.19.0, `Automata.lean`, `AutomataControls.lean`)

40 theorems, warnings as errors, no escapes, axioms within propext, Classical.choice, Quot.sound.

- Composition: `prod_beh` (the product's behaviour is the op of the two behaviours), `prod_comm`, `prod_assoc` (order independent up to behaviour), `cascade_beh` (B reading A's outputs equals B on A's trace).
- Quotients and the residual store: `hom_beh` (a homomorphism preserves behaviour), `toCanon` (every machine maps into the one residual machine, whose states are shared by all machines), `resid_eq_iff` (two states get the same residual node exactly when no word tells them apart), `prod_resid`, `prod_resid_congr` (a product's residual is a function of the two residual nodes, so the memo keyed by them is sound).
- Memo store: `build_sound`, `lookup_sound` (every stored value is the function of its key), `incr_eq_scratch` (incremental insertion in any order answers every lookup exactly as a build from scratch over the same keys), `keys_mono` (reach never shrinks), `build_nodup` (each key is computed once).
- Circuits: `ev_append` (appending never changes an existing node's meaning), `mkMux_spec`, `mkLeaf_spec` (hash-consing and reduction are sound), `synth_spec` (Shannon synthesis of a finite table returns a node equal to the table on every input, the store only grows and stays well formed).
- Controls C1 to C7, each a concrete wrong answer when its condition is dropped: quotient without output agreement, product feeding different symbols, memo key missing an input, a store that forgets, a hash-cons key without the variable, synthesis of a table that reads outside its variables, a product memo keyed by one side.
- 8 planted Lean mutants each fail to compile (`run.sh`).

Not proved: that the engines below implement these definitions (the link is executed agreement, checked at every step); canonicity of the circuit store (measured: identical in 5 orders); the learning algorithm; anything about functions outside their declared domains.

## Measured (`run.sh`, idol-lib 4ff0c5d, compiler bf96bd3 sha256 822dcb04)

Circuits, 17 idol-lib functions from 9 homes (byte classifiers in toml, json and base64, the crc32 table, md5 and sha1 round schedules, leap year and month length in toml and in date, weekday, qoi wrap and dist), 150,032 domain points, 132 output bits:
- Every output bit equals the Idol run on every point (0 mismatches); two Idol runs per function give identical transcripts.
- One store of 726 nodes holds all 17 (their circuits alone total 1,221 nodes). toml `leap` and date `leap` are written differently (`%` vs `fmod`) and get the same 128 nodes; toml `mlen` and date `monthlen` the same 66; date `leap` adds 0 nodes when admitted after toml's.
- Same final store (726 nodes, same content names, same roots per function) in 5 admission orders (history by first commit, reverse, 3 seeded shuffles).
- Work, counts not timings: incremental admission of all 17 costs 726 hash-cons calls and 1,906,800 table cells hashed in every order, the same as one build from scratch of the final set; rebuilding from scratch after every admission costs 5,640 to 9,031 calls and 10.1M to 28.4M cells depending on order.
- Controls on real data: a one-bit change to one Idol value is caught exactly once; engine mutants (swapped children, memo key cut to 8 cells, hash-cons key without the variable) each produce mismatches (up to 56,242 on weekday); dropping reduction keeps meaning but grows the store to 905 nodes.

Automata, 8 idol-lib checks: toml `runok` for bases 2, 8, 10, 16; toml `when` returning a local time and a local date; base64 `decode` with `+/` and with `-_`.
- Learned sizes: 3, 3, 3, 3, 13, 33, 9, 9 states.
- Exhaustive families, 0 mismatches each: every `YYYY-MM-DD` with year 0000..9999, month 00..13, day 00..32 (4,620,000 strings, 3,652,059 accepted); every `HH:MM:SS` and `HH:MM:SS.5` with fields 00..99 (2,000,000); every word of length 0..5 over 14 symbols for the runs (579,195); every word of length 0..4 over 12 symbols plus length 8 over 5 for base64 (413,246).
- Finding (control `date-conformance-alone-insufficient`): learning the date check with the bounded conformance suite alone stops at a 31-state automaton that passes every conformance test and is still wrong on 2,424 dates (the first is 0004-02-30); only learning against the full date family fixes it (33 states). Bounded conformance alone was not enough here.
- One residual store of 89 nodes holds all 8 languages and 10 compositions; 98 states matched existing nodes instead of being added. Same store and same canonical form of every language in 5 orders. `or(or(run2,run8),run10)` and `or(run2,or(run8,run10))` land on the same node, and so do `and(b64std,b64url)` and `and(b64url,b64std)`.
- Compositions with an idol-lib meaning, checked against both Idol predicates (0 mismatches on 13,862 to 58,830 strings each): binary runs are octal runs, octal runs are decimal runs, decimal runs are hex runs (each difference product is empty), hex runs are not all decimal (nonempty); local time or local date; strings valid in both base64 alphabets and in exactly one.
- Work: no saving measured for automata at this size. Inserting into the store cost 1,992 refinement steps and 7,086 candidate checks in total vs 2,496 refinement steps to re-minimize everything after every admission; the 10 products explored 122 pairs with the memo vs 130 without. What the store gives here is sharing, not speed.
- Automata as circuits: the 8 learned automata's next-state and accept functions go into the circuit store that already holds the 17 functions; 847 nodes alone, 490 new, 243 shared with the idol-lib functions' circuits (for example the hex-digit test inside `json.hv`). Exhaustive over every (state, byte): 0 mismatches.
- Controls: a flipped accept bit is caught by conformance; matching store nodes by output alone makes `ff` wrong for the hex run; a product memo keyed without the op returns a stale answer.

## Premises and limits, said plainly

- Automata outside their families: exact only if the source language splits no learned byte class beyond what the random tests reached and has at most k more states than the learned automaton, where k is what the conformance layers that actually ran cover (`w_method_extra_states` in `automata-summary.json`): k = 2 for the run, time and base64 checks, k = 0 for the date check, whose 33 states made the two deeper layers too large for the test budget. Its exactness rests on the full date family, not on conformance. Not proved.
- Circuits come from exhaustive tables, so only finite domains up to 2^16 points per function are covered. Functions with wider inputs (crc32 `tick` has 40 input bits, sha256 rounds 96) need white-box circuitization from the compiler's own IR; the semantic graph at bf96bd3 carries no operation-level dataflow, so this is not done.
- The engines (`circuitize.py`, `automata.py`) and the harness glue are Python, foreign to Idol. The reason: the engines need hash-consed tables keyed by tuples, and the Idol host compiler at bf96bd3 fails its own self-hosting fixpoint (idol-end-to-end ledger), so there is no Idol toolchain to depend on yet. Every source fact comes from compiled Idol code; Python only synthesizes and checks. An Idol port of the engines is open.
- Nothing schedules this; no timing claims; no claim that incremental insertion is faster for automata.
