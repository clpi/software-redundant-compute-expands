# Independent graph closure as a continuation certificate

The checker is given two independently supplied exact graph cuts, including all
edges and an exact observable identity for every terminal. A candidate cannot
submit or suppress graph edges. A digest binds the local record to the supplied
artifact and domain, but does not authenticate a remote producer or establish the
completeness of an arbitrary compiler import.

Let C(v) be a finite set of optimistic lower bounds at state v. Zero is
covered at start. For every supplied edge u→v with vector w and each member
a of C(u), require a member b of C(v) at most a+w. By induction on the edge
list of an arbitrary finite path, some member of its end's C is at most its
actual cost. Cycles, including zero-cost cycles, do not change the induction.
The checker need not know the optimal frontier or trust the producer's solver.

For acceptance, certify closure of the **old** graph; every old terminal
cover point must have a replayed replacement path to the same observation
within signed credit. Because the cover point is no greater than the actual
old path, that same replacement fits every old budget represented by the point.
For rejection, replay a **real** old path and certify closure of the **new**
graph, then exclude every new cover point at the old path's exact observation
and budget. Optimistic old bounds alone cannot witness a rejection. These
statements are about finite paths within the independently supplied cuts,
not liveness or unreachable closures in arbitrary source.

The supplied comparison uses real CPython 3.12 compiled code objects. A narrow
independent bytecode interpreter derives the complete forward graph for a
fixed 768-element integer domain and only the listed pure opcodes. Input is
part of the seam identity; exit includes status and returned payload. CPython
execution plus local instruction monitoring independently agrees on every
emitted path and return. The measure is (executed bytecode opcodes including
initial RESUME, conditional branches, arithmetic bytecode ops); not latency.
One path loses an arithmetic op credit, and each tighter coordinate budget is
refuted independently. The substitution control changes an upper-range refusal
to successful return, which no budget can repair. A spent outcome not in the
certificate, stale scope and malformed evidence refuse. Loops/side effects in
arbitrary bytecode remain out of scope; a standalone synthetic zero-cycle
control checks the separate general edge certificate verifier.

Run `python3 -W error cover_replay.py` with CPython 3.12. This is a
compiler-artifact experiment and not production Idol or a Lean proof.
