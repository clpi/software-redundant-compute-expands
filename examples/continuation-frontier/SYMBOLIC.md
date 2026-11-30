# A six-cell symbolic certificate from CPython bytecode

This extends only the compiler-artifact example in COVER.md. Input is an exact
built-in integer. Outcomes are the ordered pair (status, payload) at the same
input. The verifier models normal execution under the supported instructions;
allocation failures, asynchronous events, tracing side effects, runtime,
native Idol effects and other opcodes are outside this contract.

Write x = 2k + r for integer k and r in {0,1}. For each parity keep closed
intervals in k, possibly unbounded, and store an affine form for each integer
stack slot. A less-than test a*k+b < 0 with a>0 splits after floor((-b-1)/a);
with a<0 it splits after floor(b/(-a)) in the opposite direction. Truth of an
affine value splits off its unique integral zero, if it has one. Multiplication
requires one constant operand; &1 requires an even slope and returns constant
parity. Each rule preserves the represented values pointwise, and branch
children are disjoint and cover their parent. Forward-only control then gives
a finite, total execution partition for the supplied programs. The independent
endpoint check refuses any gap or overlap. Count (opcodes, conditional jumps,
arithmetic ops) along each path; include initial RESUME even though the
monitoring interface does not report it.

Intersect leaves of equal parity at the **same** input. On a singleton, compare
affine payloads at the unique input; on an interval with at least two integers,
equal affine forms require equal coefficients. When all status/payloads match,
the exact least uniform signed credit of replacing old with new is the
componentwise maximum of the cell deltas. This is both sufficient and
necessary: every nonempty attaining cell supplies a witness for its axis.

For the pinned three code objects, old and replacement each need six leaves.
Outside 0–255 the delta is (0,0,0). Inside, the even delta is (0,-1,1) and the
odd delta is (-2,-1,0). Thus the least uniform credit is (0,0,1); even inputs
witness the arithmetic loss, and an exterior input witnesses each zero bound.
The control missing the upper refusal differs throughout x >= 256, with
witnesses 256 and 257. A separate mutation loses only the odd payload.
These are exact claims for the stated mathematical machine. The VM regression
checks actual instruction offsets and returns on 1,777 concrete inputs per
program, including exterior integers around 512 bits. It is not a proof of all
CPython behavior, a timing win, or a Lean kernel result.

Run on CPython 3.12.14: `python3 -W error symbolic_bytecode.py`. The executable
checks the exact compiled objects used by COVER, normalizing only filename in
the local marshal identities. Results and six-region partitions are retained
in SYMBOLIC-RUN.txt.

## Replay hardening

Comparison predicates, integer stack values and return pairs are distinct
types. At this scope a branch may consume only an integer or a comparison;
it explicitly refuses a pair. It does not interpret a pair’s second element
as a truth value. Compile-and-run controls cover the refusal.

Artifact identities, partition controls and observed execution matches use
explicit checks, not Python assertions. The replay count advances only after
an exact match. The example gate ignores environment-supplied optimization
with `-E`, disables cache writes with `-B`, and runs a separate optimized
control with `-O` to check that wrong identities and VM observations still
fail. Replaying directly with inherited `PYTHONOPTIMIZE=1` gives the same
5,331 observations and exact credit, not a second independent sample.
