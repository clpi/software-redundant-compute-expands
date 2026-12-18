# Exact cap recertification without rebuilding the common partition

The correlated-region checker stays as the cold reference. The derived
index answers a narrower query: the exact uniform cap and an attaining
input, or an input witnessing semantic failure. It does not emit the
full partition or replace ordered leg receipts.

Pull each checked closed cell back into the shared quotient coordinate.
Store the vector at minus infinity and finite changes at lo and hi+1.
Aggregate all changes at the same key before checking the resulting
value. Each mismatch cell contributes one to a separate active count,
which no price can offset. Its costs need not be compared because a
positive count refuses the whole-scope query. On equivalence, each
cost axis and the optional fixed dot product are additive.

For a nonempty ordered subtree store total sum, maximum nonempty prefix
per axis, and the first attaining key. Concatenation gives each left
prefix unchanged and each right prefix translated by the left sum.
Consequently the combine in `join` is associative (including tie
witnesses). Also compare the state before the first event with the
subtree maxima translated by the minus-infinity vector. Because the
aggregate is constant between events, this returns the exact cap and
a valid input. The persistent AVL keeps untouched subtrees and
historical roots. Equal-key events coalesce; a net-zero active event
is removed from the derived view, not from any historical ledger.

For B active boundary keys and K axes, after an authenticated delta of
d distinct finite keys is known, updates take O(d K log(B+d+1))
arithmetic operations, plus a constant-length base update per parity.
A fixed-price or componentwise cap costs O(K) at the roots; an arbitrary
new price uses O(B K) exact event replay. Costs exclude integer bit
complexity, validating/deriving the delta, retaining old roots and
expanding witnesses into original per-leg evidence. The index expects
verified complete partitions/differences and is not an authority for
untrusted input or a new model of execution.

The cold checker tests fresh and retained roots, exact region values,
fixed and late weights, refusal, cancellation and adversarial
ordered key insertions. The pinned CPython receipts feed the same
index without rerunning the VM in this new replay. The example gate
separately runs the previous VM suites. Counts in PREFIX-RUN.txt are
distinct structural workload counts, not comparable timings or native
Idol measurements.
