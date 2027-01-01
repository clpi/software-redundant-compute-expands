# Incremental Horn reasoning, measured against Vampire, E, Z3 and cvc5

`horn.py` and its native build `native/horn.c` decide function-free Horn clause sets without
equality (TPTP class CNF EPR HRN) by semi-naive forward chaining over one append-only clause
log: each new fact is joined only through the rule positions it can fill, so a clause appended
later costs only the derivations it enables. Argument indexes are built only for positions a
join looks up. A refutation is printed as its derivation DAG (`--proof-json`) and re-checked by
`check.py`, which has its own matcher.

`bench/bench.py` runs every solver as its own process on the same problem with the same wall
limit and keeps each solver's full output under its sha256. Peak memory comes from `wait4` in a
tiny fork shim (`bench/memrun.c`), because a forked child inherits its parent's peak resident
size across exec. `bench/table.py` summarizes; `bench/incr.py` is the incremental benchmark
(an answer after every appended clause).

## Engines

Forward chaining runs in doubling time slices beside two more engines (`native/core.c`), and
only forward chaining, which saturates, ever answers Satisfiable:

- ordered resolution with literal selection and subsumption (two argument orders): rule bodies
  resolve against rule heads, so rules compose into lemmas. The 2^30-step counter MSC015-1.030
  takes 466 resolutions; Vampire's proof search uses 4,524.
- equivalence search: a rule pair a->b, b->a whose rewrite fixes arguments to constants (an
  object loaded into a truck) rewrites every state to a normal form, and states grow forward from
  the facts while goals grow backward from the negated conjecture until one matches the other.
  Pairs that only permute arguments (cube moves) are not used as rewrites, which leaves plain
  bidirectional search. Once its shape check passes, equivalence search gets the same share of
  each slice as forward chaining: on a reachability problem a search from both ends needs far
  fewer states than one from the facts alone.

Resolution proofs are checked by `check_res.py`, which recomputes every binary resolvent and
compares up to renaming; equivalence-search proofs are replayed as ground steps and checked by
`check.py`. Both checkers reject tampered proofs. Batch mode no longer joins a rule against facts
while the file is read: queued facts meet every rule when they come off the queue.

## Horn clauses with function symbols and equality (`native/hyper.c`)

`horn` hands a problem with function symbols over variables, or with equality, to `hyper`, a term
engine built next to it. Terms are hash-consed; unification is structure sharing over banks with
an occurs check; discrimination trees index candidates for subsumption, resolution and rewriting.
Three engines run under one strategy schedule, each attempt in a fresh forked process:

- unit hyperresolution in a DISCOUNT given-clause loop (every derived clause is a positive unit),
  complete for Horn clauses;
- the same loop on a magic-set rewrite of the problem, which runs as tabled top-down resolution
  (only what the goal can use is derived);
- ordered resolution with a Knuth-Bendix order and literal selection, so rules compose into
  lemmas, plus superposition, equality resolution and forward and backward demodulation when the
  problem has equality.

The schedule is a list of (setting, seconds) chosen greedily by `bench/make_schedule.py` from
per-setting sweeps on one half of the problems (every other problem of the sorted list); results
are reported on the other half too, because a schedule fits the problems it was chosen on. After
the list, every setting runs again with doubling slices until the time limit.

`check_hyp.py` checks every refutation independently, with its own TPTP reader and unification:
hyperresolution steps (a derived unit must be an instance of the rule head under the unifier of
the body with the parents), binary resolution, superposition (rewrite at a stated position) and
equality resolution steps (each must be a variant of the recomputed conclusion). Magic-set
proofs are printed without the magic steps, which is why instances are accepted. Tampered proofs
are rejected.

Measured (receipts in `reasoning/receipts-terms`): the 562 TPTP v9.0.0 problems of class
CNF_UNS_RFO_NEQ_HRN, 30 s, two runs in parallel, same contract as above. All 562: native 510,
Vampire 509, E 519. Held-out half (not used to fit the schedule): native 253, Vampire 255, E 257.
Every native proof checks. Native solves 3 that neither baseline solves. On the 490 all three
solve, median wall is 18.6 ms native, 21.3 ms Vampire, 12.9 ms E, and median peak memory 2.1 MB,
9.2 MB, 5.7 MB. Open: E solves 20 problems native does not, mostly condensed-detachment logic
calculi (LCL), and is faster by median. The equality class
(450 problems, CNF_UNS_RFO_SEQ_HRN): native 385, Vampire 415, E 372 (held-out half: 188, 204, 183;
held-out problems that keep equality after unfolding: 122, 130, 131), every native proof checked,
up from 340. An earlier figure of 401 is withdrawn: simultaneous superposition then also rewrote the
equation's own condition literals, which is unsound (`tests/sim-conditional-equation.p` is a
satisfiable set the old build "refuted"), and 12 of those proofs fail the fixed checker. What
closed most of the gap: literal selection as E applies it
(`--sel 8`, `--sel 9`: a clause with a negative literal always selects one, even when its head is
maximal, so units feed rules forward), goal naming (`--tgt 1`, after Twee's goal transformation as
in Vampire's `tgt=ground`: fresh constants name the goal's ground subterms by acyclic definitions,
which the checker accepts only as such), E's five clause queues (`--eh`), simultaneous superposition
(`--sim`, rewriting only the target clause), and ordered rewriting switchable per setting (`--orw`),
with schedules refitted on the training halves (`bench/sched-eq-v4.txt`, and `bench/sched-uf-v3.txt`
for the 162 problems unfolding leaves without equality, where native solves 134 against Vampire 149
and E 108). These features came from studying problems Vampire or E win, some of them in the held-out
half; the schedules saw only the training half. On the 352 all three solve: median wall 13.4 ms
native, 131.9 ms Vampire, 26.2 ms E; total wall 295 s, 352 s, 267 s; median peak memory 3.1 MB,
9.8 MB, 6.1 MB; median proof steps 35, 32.5, 38. Native is faster than Vampire on 301 of the 352.
Open: Vampire solves 31 native does not (LCL condensed detachment 16, COL combinatory logic 8, ANA 2),
E is ahead on held-out equality problems, and native's largest peak memory is 158 MB against
Vampire's 99 MB. Receipts: `reasoning/receipts-terms/v6b-soundness`.

Learning across problems. Every checked proof can feed two stores built from the training half
(`learn/build.py`, `learn/hints.py`). A lemma library (`--lem K`, file in `HYPER_LIB`) adds proved
clauses as inputs; a proof that uses one carries the lemma's own proof, which `check_hyp.py` replays
from the current problem's clauses, and a lemma loads only when every clause it cites is present
unchanged and the problem unfolds the same definitions. Hints (`--hint W`, file in `HYPER_HINTS`)
only lower the weight of clauses that match a clause from an earlier proof, so they never enter a
proof. The settings using them were swept by cross-fitting (each training problem saw only stores
from the other fold), then the schedules were refit (`bench/sched-eq-v5.txt`, `bench/sched-uf-v4.txt`,
now built into the prover). On the held-out half, with stores from the whole training half: native
191, Vampire 204, E 183 (188 before; the four gains are LCL-3 condensed detachment problems, one
LCL-3 problem was lost), every proof checked. Learning has not yet helped any equality problem. On
the 172 held-out problems all three solve: median 13.1 ms, 136.4 ms, 31.8 ms; median peak memory
3.1 MB, 9.9 MB, 6.3 MB. Receipts: `reasoning/receipts-terms/v7-learning`.

Equality as an ordinary predicate (`--ep N`), after Vampire's equality proxy, which its proof of
COL002-3 used. Equations become atoms of a second symbol that prints as `=` and has no equality
reasoning attached; the attempt adds reflexivity, symmetry and transitivity, plus congruence for each
function symbol (N >= 2) and each predicate (N >= 3), as input clauses `$ep_K`, and runs plain
resolution. Each such clause is valid with equality, and `check_hyp.py` accepts one only in one of
those shapes (`tests/ep_axioms.py`). Without the congruences the search is incomplete, so a saturated
search proves nothing. COL002-3 went from a timeout to 0.02 s. With the equality schedule refit on
the training half including these settings (`bench/sched-eq-v6.txt`), the held-out half is native
193, Vampire 204, E 183 (both gains, ANA003-1 and COL002-3, were problems only Vampire solved; none
lost), every proof checked. Receipts: `reasoning/receipts-terms/v8-ep`.

The union (`union/`): native, Vampire and E run at once on separate cores, and the first proof that
our checker accepts wins. A Vampire or E refutation is not trusted: `union/replay.py` replays it one
clause at a time through the native prover. Each clause becomes an `ext` step: the clause follows
from its parents because the parents plus the clause's negation (its variables replaced by fresh
constants) have a refutation, which the step carries and `check_hyp.py` checks. Vampire's named
definitions are unfolded. Its AVATAR splitting becomes `split` steps: a parent whose literals fall
into parts that share no variable says that one part holds everywhere, so the empty clause follows
when each part, assumed as a clause, has its own checked refutation (`tests/ext_rule.py`, 18 cases,
including tampered proofs). So a proof from any of the three solvers ends up checked by the same
checker, and a problem one of them solves can be lost only if its proof fails replay.

On all 450 equality problems, 30 s per solver (the solvers alone were run again for the same
comparison, three at a time): the union solves 428, Vampire 420, E 369 (native alone 385 in v6b).
No problem that Vampire, E or native solves alone is lost, and no proof was rejected. On the held-out
half: 213, Vampire 207, E 183. All 789 saved Vampire and E proofs from the runs alone replay and check.
Costs: the union uses three cores, its peak memory is the sum of the three (median 36 MB, maximum
2.1 GB, against Vampire's 12 MB and 0.71 GB), and the wall time includes replay. On the 420 problems
Vampire solves, the union's total wall is 419 s against Vampire's 762 s (median 0.06 s against 0.15
s); it is slower by more than 0.1 s on 30 of them, by 20 s or more on two (HWV003-1, replaying 651
steps one at a time, now 6 s with the steps replayed side by side; LCL325-3, where Vampire took 30 s
instead of 6 s with the other two solvers running). One near-limit solve is not covered: an earlier
E run solved SYO038-1.003.004 in 27 s, and E timed out on it both in the run alone and in the union.
Native's lemma library and hints were fit on the training half. Receipts:
`reasoning/receipts-terms/v10-union`.

Union v11 (`union/ufront.c`, the entry point; it hands over to `union/portfolio.py`):

- Fast path in C. The native prover runs alone for 0.1 s. If it proves the problem and `union/cchk.c`
  accepts the proof, that is the answer: one process, one core, the native prover's memory, no
  Python start (GRP001-1: 19 ms and 2.8 MB end to end, driver included). `cchk.c` is a C port of
  `check_hyp.py` for native proofs. It never accepts what `check_hyp.py` rejects
  (`tests/cchk_cross.py`: 176 native proofs and 687 tampered copies, every verdict the same); what it
  does not handle, or rejects, goes to `check_hyp.py`. In every other case the full portfolio runs with
  every solver from the start, so the problems solved are the portfolio's.
- Z3 as axiom selection (`union/z3core.py`). Z3's unsat core names the clauses its refutation needs;
  Vampire proves the problem from those clauses, and that proof is replayed and checked against the
  whole problem like any other. Z3's own verdict is never trusted. It solves HWV004-1, which none of
  native, Vampire or E solves alone in 30 s (Z3 core 13 s, Vampire on the core 0.4 s, replay 5 s,
  checked). It starts 1 s after the others, since it pays off only on hard problems.
- Replay without search. Most steps of a Vampire or E proof are one resolution, superposition or
  equality resolution, or a short rewrite chain. `replay.py` tries the named literals and positions
  of the parents first (at most 4 ms a step) and emits the inference itself, which `check_hyp.py`
  repeats with no search (new rule `chain` for up to three in one step; `tests/chain_rule.py`). Only
  what it cannot match goes to the native prover as an `ext` step. On all 789 saved Vampire and E
  proofs: every one still checks, and the steps that need the prover's search fall from 23,581 to
  3,970.
- `portfolio.py`: checks run in a pre-loaded checker process (`union/zygote.py`), each solver gets the
  full limit from its own start, and `run.py` records the whole run's external wall time.
- Baselines: `bench/tosmt_eq.py` turns these problems into SMT-LIB for Z3 and cvc5 (every symbol gets
  a `t_` prefix: a TPTP symbol named `not` or `or` made cvc5 refuse the file).

The full rerun of all 450 against Vampire, E, Z3 and cvc5 is in progress; its numbers go here when it
ends.

General clauses (union v12). Problems that are not Horn now go through the union too: Vampire's and E's
proofs are replayed in general clause form and checked by `check_gen.py`, so the union no longer stops
at Horn problems.

- `check_gen.py` checks refutations with any number of positive literals: resolution, factoring,
  superposition (also E's simultaneous form), equality resolution and factoring, subsumption weakening,
  chains of up to 24 inferences, tautologies, case splits, and AVATAR split names read as definitions.
  Every step names its literals and position; the checker computes the one unifier and never searches.
  `tests/gen_rule.py`: 44 cases (now also the `lemma` step), each rule's correct step accepted and its tampered copies rejected.
- `union/replay_gen.py` replays E proofs by following E's own derivation term (`rw(spm(26, 26), 18)` and
  so on) between the named clauses only, and Vampire proofs by trying the named parents' literals and
  positions. Contextual literal cutting and subsumption resolution become a weakening plus a resolution.
- `union/avatar_gen.py` reads Vampire's AVATAR proofs as definitions: each split name stands for "this
  component holds for all values of its variables", so every clause Vampire prints is an ordinary
  clause, a split is one step, and Vampire's SAT step is redone as our own resolution refutation (a
  small CDCL solver whose learned clauses are written out as resolution steps; Vampire's RAT steps are
  not used, since a RAT clause need not follow from its parents). The definitions are a conservative
  extension, so the refutation refutes the problem. The proof is as long as Vampire's; the case-split
  translation is kept as a fallback.
- Developed on the GRP problems only (spent family); 252 non-Horn GRP problems, 5 s per prover: every
  E proof that finished replays and checks, and 61 of the first 65 Vampire proofs. Numbers for the full
  set go to the ledger.

Our own prover on general clauses (`native/sup.c`, union v13). The union's own engines stopped at Horn
clauses; `sup` proves any clause set and its proofs go straight to `check_gen.py`, with no replay.

- Superposition and ordered resolution with Knuth-Bendix order and negative literal selection; forward
  and backward demodulation and subsumption; simplify-reflect with unit clauses; equality resolution
  and factoring. Clause selection mixes a goal-first queue (clauses descended from the negated
  conjecture, conjecture symbols weighed lighter), a weight queue and an age queue.
- Case splitting with names: a clause whose literals fall into parts sharing no variable becomes a
  clause over names (one per part), and each part comes back as `~P | part`. Name literals ride along
  in every inference and are never selected. A small DPLL over the clauses made of names alone picks
  which names hold and freezes clauses that the choice contradicts; when no choice is left, its
  refutation is written as resolution steps. All of it uses the `define`, `splitdef` and `comp` steps
  `check_gen.py` already reads, so the proof is checked like any other.
- It never answers Satisfiable. `tests/sup_smoke.py`: equality, case analysis and group problems
  proved and checked, a satisfiable set not refuted, the theory-lemma loop, and a tampered lemma
  rejected.
- Shared lemma library (`learn/sup_lib.py`). `theory` saturates each set of included axiom files
  alone (no problem's own clauses, no proof of any problem) and keeps the small clauses found, each
  with its proof; on the group axioms it finds the standard rewrite rules (inverse of an inverse,
  inverse of a product, and so on). `extract` keeps clauses that checked proofs derived from axioms
  alone. `select` gives a problem the lemmas whose proofs start from its own clauses; `sup --lib`
  starts from them and writes each as a `lemma` step carrying its whole proof, which `check_gen.py`
  checks again, so a lemma can save search but cannot make a wrong proof pass.
- `union/portfolio.py` runs `sup` beside the Horn engine, Vampire, E and Z3-core (`SUP_LIB` names a
  library to select from).

Measured (10 s wall, one core per solver, 4 at a time; every sup proof checked, none rejected):

| set | sup | sup schedule | E 3.5.12 --auto | Vampire casc | schedule, not E | schedule or E |
|---|---|---|---|---|---|---|
| GRP non-Horn, 252 (development family) | 220 | 220 | 247 | 252 | 3 | 250 |
| held out, 300 unsatisfiable CNF from 20 families sup was not developed on | 161 | 170 (tuned here) | 213 | 220 | 5 | 218 |
| fresh, 300 more from the same 20 families, disjoint from the held-out list | | 157 | 218 | 226 | 2 | 220 |

`native/supsched` runs sup's default strategy for half the limit, then no literal selection, no
splitting and an even queue mix for the rest; the union runs it. Its three extra strategies were
picked by trying them on held-out problems sup missed, so the held-out schedule figure is tuned on
that set; `bench/fresh300.txt` (seed 20261212) is the clean test of the schedule. On GRP, sup went 56 (first version),
58 (backward simplification), 220 (splitting, simplify-reflect, goal queue). The held-out list is `heldout300.txt` (seed 20261211); no family in it was looked at
while building sup. sup is still behind E and Vampire; all three run inside the union, and the union
keeps any proof that checks. Theory lemmas: on GRP 58 with and without; held out 161 without and 160
with (one lost, none gained), proofs used lemmas in 60 problems, and search time over the 160 problems
both solved fell from 65.7 s to 44.8 s. Selecting lemmas costs about 0.3 s a problem (not in those
times), so in wall time the library is about even today.

Indexing and the learned schedule (union v14). Profiling the problems that E solves and sup did not
showed time going to the same few walks over every kept clause, so each became an index or a cache:

- Discrimination trees for forward subsumption (each clause filed under its most specific literal),
  for unit simplify-reflect, and for rewriting with unit equations (used once a symbol has more than
  16 rules). Backward rewriting tries only the new rule against the kept clauses.
- Subsumption of many-literal clauses first checks that every literal has a partner on its own, then
  matches the scarcest literals first, and stops when time is up. On SYO653-1 this alone gives about
  three times as many clauses processed per second.
- Cached per-term weight, symbol mask and variable counts for the term order; instantiation shares
  repeated subterms; rewriting edits a clause in place; superposition goes into the larger side of an
  equation only (`--noside` turns that off, and the schedule keeps one strategy without it).
- `learn/sup_schedule.py` builds `native/sup.schedule` by greedy cover over 14 measured strategies
  (4 s each on the 600 development problems, every proof checked, none rejected); `native/supsched`
  reads it.

Development set, held-out 300 plus fresh 300 (4 s, default strategy): 301 before this work, 318 after.
All 14 strategies together solve 365 of the 600; the schedule solves 361 in-sample. Fitted on one half
and tested on the other, it solves 175 against 158 for the best single strategy, and 179 against 167.

Sealed sets (10 s wall, one core per solver, 4 at a time; each list drawn once, disjoint from every
earlier list and from GRP, SET, SYN and SWC, and run once after sup and its schedule were frozen;
hashes and logs in `reasoning/receipts-sup-v14` and `-v15`):

| sealed set | sup schedule | E 3.5.12 --auto | Vampire casc | all three | sup, neither other |
|---|---|---|---|---|---|
| `bench/test3.txt`, 300 (seed 20261213), sup before the indexes | 172 | 215 | 221 | 242 | 0 |
| `bench/test4.txt`, 300 (seed 20261214), sup with the indexes and schedule | 175 | 200 | 217 | 231 | 0 |

On test4 sup solved 5 problems E did not, and lost one (SYO653-1) to a time overrun inside
subsumption, which the subsumption change above fixes; that change came after the sealed run, so the
175 does not include it. sup is still behind E and Vampire on the sealed sets; the gap to E went from 43
to 25.

E's searches inside sup (union v15). E picks a search per problem; on the 600 development problems it
picked 77 different ones, and 77 problems E solves were solved by none of sup's 14 strategies.

- `sup --heur DEF` reads E's heuristic definitions, `(N.Name(priority,args...),...)`: one passive queue
  per part, picked N times each in turn, ordered by the priority function, then the weight, then age.
  Clauseweight, Refinedweight, PNRefinedweight, ConjectureRelativeSymbolWeight, ConjectureSymbolWeight,
  OrientLMaxWeight and FIFOWeight are computed as E describes them; other names weigh like
  Refinedweight. `--heur e` is E's default definition.
- `--sel 4` to `--sel 8` are E's SelectComplex, SelectComplexExceptUniqMaxHorn,
  SelectComplexExceptRRHorn, SelectMaxLComplexAvoidPosPred and SelectNewComplexAHP (negative literals
  only; where E also selects positive literals, sup does not).
- 49 of E's configurations map to sup options (heuristic, selection, `--kbow` for invfreqrank,
  `--nosplit` when E does not split); 24 were screened on the 77 problems (23 solved, none before), and
  the 7 that covered them best ran on all 600 (304 to 325 each, every proof checked, none rejected).
- The schedule is rebuilt from all 21 strategies: 378 of 600 in-sample (361 before); fitted on one half,
  179 against 160 for the best single strategy, and 187 against 167.

| sealed set | sup schedule | E 3.5.12 --auto | Vampire casc | all three | sup, neither other |
|---|---|---|---|---|---|
| `bench/test5.txt`, 300 (seed 20261215), sup with E's searches | 188 | 213 | 220 | 238 | 1 (HWV003-2) |

On test5 the three together solve 238, one more than E and Vampire together; sup is still behind each of
them alone (frozen hashes and logs in `reasoning/receipts-sup-v16`).

Wider search family (union v16). 23 more of E's configurations and lazy variants (`--lazy`: a new clause
waits unsimplified and is rewritten, reduced and checked for subsumption when picked, as in E's DISCOUNT
loop) ran on the development problems, every proof checked and none rejected; all 49 strategies together
solve 412 of the 600 (397 before). The schedule is rebuilt from them with short slices (0.05 s up):
385 of 600 measured, and fitted on one half, 375 on the other halves against 366 for the earlier schedule.
The discrimination trees are now perfect (a repeated variable must stand for one subterm), which keeps
the search the same and makes it about 15% faster on LCL019-1.

Two ideas were measured and not switched on. `learn/sup_choose.py` picks strategies per problem from
its nearest development problems (`sup --features`); fitted on one half it solved 376 on the other halves,
against 375 for the plain schedule, which is no real gain. `SUP_CARRY=1` makes each strategy in the
schedule hand its small derived clauses, with their proofs, to the next as checked lemmas: 14 against 11
on the 77 problems only E solved, but 371 against 385 on all 600, so it stays off by default.

| sealed set | sup schedule | E 3.5.12 --auto | Vampire casc | all three | sup, neither other |
|---|---|---|---|---|---|
| `bench/test6.txt`, 300 (seed 20261216), the 49-strategy schedule | 183 | 203 | 215 | 227 | 1 (NUM049-1) |

Hashes and logs in `reasoning/receipts-sup-v17`. sup is still behind E (by 20) and Vampire (by 32).

### Goal-directed definitions (union v17)

On the two spent sealed sets Vampire solved 69 problems sup missed. Replaying Vampire's own winning
strategy on those with one option changed at a time: turning off its goal transformation (`tgt`,
from Twee) cut 28 solved to 14, while KBO in place of LPO cut it only to 25. So sup now has it:
`--tgt` gives every compound ground subterm of a negated conjecture a fresh constant `sF` with the
definition `sF = t`, and folds the conjecture bottom up, one superposition by a definition per
subterm. Under KBO each definition orients `t -> sF`, so completion works on the goal's own terms.
The checker has one new rule, `fundef`: a new function symbol over distinct variables, defined by a
term without it, which is a conservative extension (`tests/gen_rule.py` has its accepted and rejected
cases). On the 600 development problems `--tgt` with E's default heuristic solves 327, and the 22
`--tgt` strategies together solve 21 problems none of the 49 earlier strategies did (433 in all, 0
rejected). The schedule is rebuilt from 71 strategies: 408 of 600 measured end to end (385 before).

A harness bug turned up on the way: the bench runners passed `--heur '(...)'` with its quotes, and the
parser read the quote as an unknown first queue with ratio 0, so every earlier development run of an E
heuristic measured the definition without its first queue. Sealed runs went through `supsched`, which
never quoted, so their numbers stand. The schedule now names those measured definitions exactly, and
`--heur` refuses anything not starting with `(`.

Learned clause choice (ENIGMA style: hashed clause features, logistic regression on which picked
clauses ended in 893 of sup's own checked proofs) was measured fitted on one half and tested on the
other: 134 and 155 against 149 and 156 for the same heuristic without the learned queue. Not adopted.

| sealed set | sup schedule | E 3.5.12 --auto | Vampire casc | all three | sup, neither other |
|---|---|---|---|---|---|
| `bench/test7.txt`, 300 (seed 20261217), goal transformation, 71-strategy schedule | 214 | 224 | 237 | 251 | 2 (LAT393-2, REL021-2) |

The first sup pass on test7 lost its proof files (the scratch runner had no output directory) and was
rerun with the same frozen binary and schedule: both passes claimed the same 214, and all 214 proofs
of the rerun checked. One problem (SWV424-1.050) overran the outer wall-clock limit and counts as
unsolved. The gap is now 10 to E (20 on test6) and 23 to Vampire (32). Hashes and logs in
`reasoning/receipts-sup-v18`.

### Definition unfolding, E's exact settings and Vampire's options (union v18)

On a ring problem (RNG019-6) that E and Vampire both solve in 0.01 s and none of sup's 71 strategies
solved in 4 s, E's proof starts by unfolding `associator(X,Y,Z) = ...`: E replaces every equational
definition `f(X1..Xn) = t` (the Xi distinct, f not in t, t at most 20 heavier) by its right side before it
searches, and sup did not. Now:

- `--unfold` does the same, each replacement written as a superposition step from the definition, so
  `check_gen.py` checks it as any other step. 152 of the 600 development problems have such definitions.
  RNG019-6 now takes 0.04 s.
- `--kbow 2` gives symbols E's exact `invfreqrank` weights (the most frequent symbols weigh 1, each rarer
  frequency one more, constants 1); `--kbow` stays the earlier 1-to-4 version. `--psel` is E's P-selection
  (with SelectComplex's last branch, every positive literal is selected too), `--initfirst` is E's
  `prefer_initial_clauses`. `--uord` puts the input clauses into the queues in E's Uniqweight order
  (lightest first, ties in file order), as E does before it starts, so the age queue and every weight tie
  follow E's order and not the file's. On FLD070-4, with one fixed E heuristic on both sides, sup took the
  file's 4- and 6-literal axioms first, then their 7- and 8-literal resolvents, and made about 245 clauses
  per given clause to E's 24. With `--uord` it takes 143 given clauses to E's 130 and proves it in 0.05 s.
  On 60 development problems under that heuristic, sup goes from 35 to 40 proofs, E has 38.
- Running E's own strategy inside sup, to find where the two still differ. E picks its search strategy in a
  second stage (the "Search class" configuration that `eprover --auto -v` prints, then
  `--print-strategy=NAME`), and its term order is what that strategy names, not what the first dump says.
  sup now builds those orders itself: `--kbow 4` is E's `precedence` weights (1 plus the symbols below,
  E's 21 internal symbols counted where E puts them), `--kconst 1|g` is `to_const_weight`, `--prec c` and
  `--prec m` are `invfreqconjmax` and `invfreqconstmin`; `--symw FILE` reads weights and ranks a debug
  build of E printed. Under `--eexact` sup now also follows E where it had differed: Clauseweight and
  Refinedweight count an equation's `=` and not `$true` (E's EqnCorrectedWeight), ConjectureRelativeSymbolWeight
  takes E's argument order, ConjectureTermPrefixWeight is E's (it used to fall back silently to Refinedweight),
  a selected positive literal is never paramodulated from, a new clause is weighed with its selection (an
  input clause without), subsumption waits until a clause is picked (an active unit still deletes a matching
  literal at once, as E's rewriting does), and the queue turn is not lost at the end of `--presat`.
  `--ecanon` is E's ClauseSetCanonize order (literals inside each input clause, then the clauses, which
  decides between inputs of equal Uniqweight). On FLD038-1 sup now takes the same first 96 given clauses as E
  in the same order. On the 20 problems of test8 that only E solved and that E's first strategy solves
  alone in 10 s, sup with that strategy now proves 9 (it proved 2), every proof checked. On the 178
  development problems the schedule misses, sup with E's per-problem strategy proves 7, 2 of them new to
  the candidate pool. None of this changes a run without these options (288 runs of every schedule slice
  give the same counts as before).
  A second round: `--csr` is E's contextual simplify-reflect, which every one of those E strategies turns on
  (when a clause is picked, a literal goes if an active clause subsumes the clause with that literal negated;
  the step is a resolution whose resolvent is the clause without the literal, so the checker replays it, and
  the step is skipped when the resolvent would be anything else). Under `--eexact` the literals of a new
  clause are in E's order (the clause rewritten into first, then the clause the equation or positive
  literal came from, positive literals first), a picked clause is re-sorted as E's ClauseSubsumeOrderSortLits
  does before selection (selection breaks ties by that order), and inferences are made in E's order
  (factors, equality resolvents, then the given clause into every active clause from its last literal, then
  every active clause into it). FLD038-1 now follows E for 195 picks (96 before); the 20 problems give 10
  proofs (9 before) and the 126 development misses with an E strategy give 9 (7 before), all checked, and
  288 runs without these options are again unchanged.
- From Vampire's options, found by switching them off one at a time on the problems only Vampire solved:
  `--tgt 2` (goal definitions over variables: a goal subterm with variables gets `sF(X1..Xk)`, the new
  symbols lowest in the precedence, so `t -> sF(..)` orients), `--lpo` (a memoized lexicographic path
  order in place of KBO), `--prec o|r|F` (first occurrence, reverse arity, more frequent greater),
  `--nwc X` (clauses not derived from the goal weigh X times as much), `--lrs` (from a tenth of the time
  on, a new clause no queue would reach before the limit is dropped) and `--urr` (unit-resulting
  resolution, as a chain of binary resolution steps).

With every new option off, sup searches exactly as before (same given, kept and generated counts on 40
development problems for three strategies). `tests/sup_smoke.py` has a case for each new option; every
proof checks (38 cases).

33 new strategies were measured at 4 s on the 189 development problems the earlier schedule missed
(two of them, the strongest old strategy with `--unfold` and E's own setting with `--unfold --kbow 2
--prec f`, on all 600: 348 and 334). All 104 strategies together solve 458 of the 600 (431 before), every
proof checked and none rejected. The schedule is rebuilt from all of them: fitted on one half, it solves
206 and 198 on the other halves, against 196 and 196 for the earlier strategies. End to end on the same
machine at 10 s: 422 of 600, against 407 for the earlier schedule (17 gained, 2 lost).

| sealed set | sup schedule | E 3.5.12 --auto | Vampire casc | all three | sup, neither other |
|---|---|---|---|---|---|
| `bench/test8.txt`, 300 (seed 20261218), unfolding and the 104-strategy schedule | 205 | 220 | 227 | 244 | 2 (LAT255-1, LCL250-10) |

Every one of the 205 proofs checked. The earlier schedule, run once on the same set afterwards for
comparison, solves 201 (10 gained, 6 lost). sup is still behind E (by 15 on this set) and Vampire (by 22).
What E still does that sup does not: several of its clause weight functions (ConjectureTermPrefixWeight,
RelevanceLevelWeight2, StaggeredWeight, SymbolTypeweight) weigh like Refinedweight in sup, and those
appear in E's settings for the logic calculi (LCL) it solves quickly. Hashes, logs and every strategy's
measurements in `reasoning/receipts-sup-v19`.

Schedule v20, built from a training pool 3.6 times the size of the development set. The pool is every
Unsatisfiable CNF problem in the TPTP subset not already used in any list (2,444), less the 300 drawn
and frozen as `test9` before any run (seed 20261219): 2,144 problems, listed in `bench/train2144.txt`.
36 strategies ran at 1 s on all of them, and the 9 strongest at 8 s on the 419 that none proves in 1 s
(45,126 proofs, every one checked, none rejected). Three of them are E's settings run with the
`--eexact` rules and `--csr`: at 1 s they are the two best single strategies (1,416 and 1,403 of 2,144,
the best earlier one 1,391), and at 8 s they prove 61 of the 419 hard problems, 32 that no other
strategy proves. The greedy cover over all of it gives a 16-slice schedule. Fitted on four fifths of the
pool and scored on the fifth left out, five ways: 1,726 against 1,668 for the earlier schedule. End to
end at 10 s on one fifth (429 problems, the schedule fitted without them): 345 against 337 (9 gained,
1 lost). A picker that chooses short slices per problem from problem features, and a short prefix with
one long run picked per problem, were both measured and both did worse than the one schedule held out.
Simulator, data, scripts and logs in `reasoning/receipts-sup-v23`.

| sealed set | sup schedule | E 3.5.12 --auto | Vampire casc | all three | sup, neither other |
|---|---|---|---|---|---|
| `bench/test9.txt`, 300 (seed 20261219), schedule v20 | 252 | 247 | 271 | 277 | 2 (SET098-6, SET104-6) |
| `bench/test10.txt`, 300 first-order (seed 20261220), checked front end, `sup_fof.schedule` | 207 | 205 | 238 | 251 | 1 (SEU192+2) |
| `bench/test11.txt`, 400 first-order (seed 20270101), checked simplification, retrained `sup_fof.schedule` | 309 | 287 | 335 | 347 | 2 (LAT339+1, NUM596+1) |
| `bench/test12.txt`, 400 first-order (seed 20270102), two more axiom-selection slices | 327 | 296 | 343 | 352 | 7 (GRP654+3, KLE016+3, KLE045+1, NUM478+1, SEU179+2, SEU193+2, SEU199+2) |

Every one of the 252 proofs checked. test9 is drawn from the same pool as the training problems, so
unlike test3 to test8 it includes GRP, SET, SYN and SWC (244 of its 300); it is not comparable with the
earlier sets. On those 244: sup 215, E 210, Vampire 229. On the other 56: sup 37, E 37, Vampire 42.
Schedule v19, run once on test9 afterwards for comparison, solves 242 (v20 gains 10, loses none). sup
alone now solves more than E on a sealed set and is still behind Vampire, by 19. Hashes and logs in
`reasoning/receipts-sup-v23/t9`.

Splitting (AVATAR) gets a CDCL solver. sup already split clauses into named parts, but the label clauses
went to a small DPLL that started over at every new clause and scanned every clause at every step: on
SYN457-1 that was 99% of the run time. The new solver keeps two watched literals per clause, learns at the
first unique implication point, keeps its watches and learned clauses from one call to the next, and makes
the same choice the DPLL made wherever the DPLL would, so case splits pick the same names as before. Each
learned clause is written as the chain of binary resolution steps that derives it, so check_gen.py checks
the SAT part of a proof as it checked the DPLL's (`--olddpll` keeps the DPLL). SYN457-1 goes from a 10 s
timeout to 0.07 s, SYN470-1 to 0.02 s, SYN488-1 from 8.3 s to 0.02 s. On the training pool at 1 s, each of
the 15 strategies that split proves 20 to 64 more problems; at 8 s on its 419 hard problems, tge goes from
16 to 39. End to end at 10 s with schedule v20 unchanged: 355 against 350 on 429 held-out training problems
(5 gained, none lost), and 256 against 252 on test9 (4 gained, none lost; test9 is spent, so this is a
development number). Every proof checked. Rebuilding the schedule around the new solver gains nothing
held out (1,768 against 1,767), so v20 stays. Of the 25 test9 problems E or Vampire proves and sup did not,
17 are now proved within 10 s by at least one of sup's 36 strategies; 8 by none. Receipts in
`reasoning/receipts-sup-v24`.

First-order problems (TPTP fof) get a checked front end. `fof/fof2cnf.py` puts each formula (the conjecture
negated) in negation normal form, replaces every existential variable by a fresh function of the universal
variables it depends on, and multiplies out to clauses, naming a subformula with a fresh predicate when a
disjunction would grow past 48 clauses. It writes a certificate, and `fof/check_fof.py`, which shares only the
TPTP reader, checks it: it builds the normal form itself, matches the certificate's formula node for node
(each Skolem function fresh, used for one existential, its arguments distinct universal variables that cover
everything the existential depends on), checks that every name is fresh and names exactly its subformula,
and that every output clause follows from its source in three-valued evaluation. A model of the problem then
extends to a model of the clauses, so a proof that check_gen.py accepts refutes the problem. `--sine TOL:DEPTH`
leaves out formulas that SInE does not select, which keeps this sound. `bench/run_fof.sh` converts and proves
within 10 s in all and runs both checkers on every proof; `native/sup_fof.schedule` has 18 slices from
one-second runs of 52 strategies on 1,000 first-order training problems, 6 of them on the SInE clause set
(slices marked `@alt`). All 4,802 development problems convert and check but one (SYN007+1.014, nested
equivalences, gives up), in 0.06 s on average. Held out at 10 s, 800 problems in two samples: sup 613 (with
the clause-form schedule v20, 594), E 599, Vampire 673. One slice had run 16 s past a 1 s limit on a big goal
(E-style goal weights grew without bound); sup now checks the clock there and between inference pairs, and the
clause-form held-out set is unchanged (355 of 429, the same problems).

Sealed test10, drawn from the 5,102 unused first-order problems before anything ran on them and run once at
10 s: sup 207, E 205, Vampire 238, all three 251; every sup proof checked end to end. sup proves 24 that E
misses and 4 that Vampire misses; Vampire proves 35 that sup misses. Receipts in `reasoning/receipts-sup-v25`.

Closing the gap to Vampire. On the 44 test10 problems sup missed, sup on Vampire's own clause form proved 8
and on ours none, and the schedule left time unused whenever a slice ended early. Four changes follow.
`fof/fof2cnf.py` now simplifies after clause form: equality resolution on X != t with X not in t, constants
made equal by ground unit equations rewritten to one of them, unit resolution with ground unit clauses (and
the clauses they subsume left out), axioms that only define a predicate used nowhere else left out, and
clauses with a pure predicate left out. Each kept clause records its clause before simplification and the
steps; `check_fof.py` checks that clause against its source as before and replays every step and every unit
it uses, and refuses a step that is not sound. All 2,580 development problems convert and check, full and
SInE. `native/supsched` gives each slice its share of the time still left. sup gets `--sld`, goal-directed
backward chaining for a slice (it proves NUM310, NUM329 and NUM346, short Horn chains selection had blocked),
lookahead selection (`--sel 9` to `12`), and a cap on term depth (1,000: deeper input is refused, a deeper
inference is not made), which bounds every recursion so sup runs in a small stack (deep terms in
SYN986+1.006 crashed it before). Simplification work in the converter is capped too. The schedule is retrained from 59 strategies at 1 s on 700 development problems no prover
had run on, then the 26 best at 5 s on the 130 none proved. On 400 held-out development problems at 10 s:
the test10 system 296, the new converter with the old schedule 307, the new system 312; E 287, Vampire 331.

Sealed test11: the subset had no unused first-order problems left, so test11 is 400 of the 2,980 development
problems no prover had run on (they had only been through the converter check), drawn before this round's
work touched them and run once at 10 s: sup 309, E 287, Vampire 335, all three 347; every sup proof checked
end to end. sup proves 43 that E misses and 4 that Vampire misses; Vampire proves 30 that sup misses. As a
share of the set, the gap to Vampire went from 10.3 points on test10 to 6.5 on test11 (different sets; the
same-problem comparison is the 296 to 312 above). Receipts in `reasoning/receipts-sup-v26`.

Round 3 went after the problems only Vampire proves. On the 400 held-out development problems Vampire proved 27
that sup missed, and its own winning strategy on 19 of them used SInE axiom selection, mostly shallow (depth 1 to
30, tolerance 2, generality threshold 4 to 16), where sup had one deep setting. The converter's SInE now takes
`TOL:DEPTH:GEN` (GEN is Vampire's generality threshold), `supsched` runs a slice marked `@alt:NAME` on the clause
file `SUP_ALT_NAME` names, and `bench/run_fof.sh` makes those files from `FOF_SINES`. The schedule keeps every
slice it had and adds two learned ones (tolerance 2 at depth 2; tolerance 2 at depth 30 with threshold 10). On one
machine at 10 s the held-out 400 go from 312 to 316, none lost. Sealed test12: 400 of the 1,415 development
problems no prover had run on, drawn before this round's work started and run once at 10 s: sup 327, E 296,
Vampire 343, all three 352, every sup proof checked. Vampire proves 23 that sup misses; sup proves 7 that neither
E nor Vampire proves. The gap to Vampire is 4.0 points of the set (6.5 on test11; different sets). Round 3 also
capped the converter's simplification work and the prover's term depth (1,000), so a crafted input can no longer
make either run away. Receipts in `reasoning/receipts-sup-v27`.

build: `cc -O2 -o union/ufront union/ufront.c && cc -O2 -DCCHK_MAIN -o union/cchk union/cchk.c && cc -O2 -o native/sup native/sup.c -lm`.
rerun sup on first-order problems: `ROOT=TPTP bench/run_fof.sh LIST OUTDIR` (lists `bench/test10.txt`, `bench/test11.txt`, `bench/test12.txt`; tests: `tests/fof_smoke.py`).
rerun sup: `ROOT=TPTP bench/run_sup.sh LIST OUTDIR` (env SUP, e.g. `native/supsched` with SUP_BIN, LIMIT, LIBF; lists `bench/grp-nonhorn.txt`, `bench/heldout300.txt`, `bench/fresh300.txt`, `bench/test3.txt` to `bench/test9.txt`, `bench/train2144.txt`).
run: `PORTFOLIO=union/portfolio.py HORNC=native/horn union/ufront PROBLEM.p ROOT --limit 30`.

## Measured (receipts in the project files, `reasoning/receipts-hrn254-v4`)

254 TPTP v9.0.0 problems of class CNF_UNS_EPR_NEQ_HRN, 30 s wall limit, three runs in parallel
on 4 cores, all solvers in one run file. Vampire 5.1.2 (casc mode), E 3.5.12 (--auto), Z3 and
cvc5 1.4.2 (cvc5 with full-saturate-quant) on an SMT-LIB translation.

| solver | solved | median wall* | total wall* | median peak memory* | median proof steps* |
|---|---|---|---|---|---|
| native | 248 | 7.4 ms | 2.5 s | 2.8 MB | 6 |
| Vampire | 247 | 14.8 ms | 14.2 s | 9.3 MB | 6 |
| E | 242 | 23.3 ms | 16.4 s | 7.4 MB | 4 |
| Z3 | 235 | 34.6 ms | 22.1 s | 36.3 MB | - |
| cvc5 | 229 | 159.9 ms | 172.8 s | 48.7 MB | - |

\* on the 229 problems every solver solved. Every native refutation was checked. Native solves
everything any other solver solves, plus PLA031-1.008, which none of them solves in 30 s
(17.6 s, 49-step checked proof). Head to head with Vampire on the 247 both solve: native uses
less memory on all 247 and is faster on 231. Proof steps are counted differently per prover
(native: hyperresolution or resolution steps; E: its proof object lines), so that column is a
rough comparison only.

Losses, open: Vampire is faster on 16 problems, 15 of them by under 7 ms on runs of about 10 ms
(start-up noise) and SYN102-1.007.007 by 0.35 s (0.47 s against 0.12 s). E's proofs are shorter
by median. Nobody solves PUZ056-2.015 and up (Towers of Hanoi, 15 to 30 disks) in 30 s; that
needs tower-moving lemmas with side conditions, which neither new engine finds yet.

Fixed on the way: the first native run saturated after every clause, so on the Rubik's cube
problems (PUZ037-2/3) it explored the subgroup generated by the first four moves before the moves
that reach the goal arrived. The incremental harness also lost native's answers when it timed
out, because they were not flushed; each answer is now flushed.

After v4 (build with the equal share and a replay fix): native still solves the same 248, all
248 proofs check, total wall on them drops from 21.8 s to 10.5 s, and PLA031-1.008 drops from
17.1 s to 5.8 s. The replay fix: a rule whose head has a variable its body leaves free (rule1 of
PUZ056-2, the smallest disk moved to any peg) was replayed with that variable set to the first
constant, so the PUZ056-2.010 proof failed the checker; the replay now unifies the head with the
goal it was reached from, as the backward step did. Answer after every added clause, 30 problems,
5 s per answer, on the 19 that all five solvers finished (5,677 prefixes): native decides all
5,677 in 1.3 s total; Z3 decides 5,676 in 258 s, E 5,671 in 288 s, Vampire 5,674 in 666 s, cvc5
196 in 12,301 s; no decided answer disagrees with the majority, and native is faster and lighter
than every other solver on all 19 (PUZ037-2: 0.18 s, Z3 0.59 s).

Proofs: every native refutation in the v4 run checks. The 4,194,305-step forward proof of
MSC015-1.022 that ran the checker out of memory before is now a short resolution proof.
