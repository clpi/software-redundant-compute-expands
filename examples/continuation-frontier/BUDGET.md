# Reprice a certified rewrite without reopening its proof

The two queries in `budget.py` are **different contracts** applied to the same
aligned, immutable semantic and cost regions. Independent caps require
`d_i <= cap_i` for every axis. A weighted query requires
`sum(w_i*d_i) <= cap`, with nonnegative exact integer weights and a signed
integer cap (common-denominator rational weights/caps can be scaled to this).
A caller that requires both must intersect the two safe subsets. A weighted
query is not evidence of Pareto improvement or permission to waive hard caps.

Intersect the two total pinned partitions over the same input. If status
differs, the entire intersection is a semantic disagreement. Otherwise split
on the zero of the affine payload difference. An affine difference is either
identically zero, never zero over the integers, or zero at one integer in
the cell. This gives the exact same-input agreement subset, even when two
unequal affine forms coincide at one point. The ordered status/payload is
checked before cost and cannot be traded for credit.

On each agreeing cell the signed cost difference d is constant. Thus the
safe set is exactly the union of cells that pass the chosen inequality, and
each excluded nonempty cell supplies one concrete counterexample and its
violated axes or semantic reason. Over a nonempty all-agreeing domain the
least uniform bound is the componentwise maximum, or the maximum of the
dot products, respectively. Each maximum is attained and the checker returns
a witness. These operations generally do not commute: sum of per-axis maxima
can charge costs that never occur on the same input. Align once; subsequent
queries reuse the rows and do no bytecode import, execution or symbolic split.
With m aligned rows and k axes, each query costs O(mk) arithmetic operations
plus output, excluding integer bit costs. There is no claim of optimal indexing.

At the CPython 3.12.14 pin, vectors are (0,0,0) on exterior paths,
(0,-1,+1) on in-range even inputs, and (-2,-1,0) on in-range odd inputs.
The least uniform independent credit is (0,0,1). The exact least uniform
weighted credit is max(0,w_arithmetic-w_branch): the odd term is nonpositive
and unchanged exterior paths attain zero. Equal positive weights therefore
admit this rewrite at scalar cap zero, although independent zero caps reject
every in-range even input, including 0. When arithmetic is weighted more
than branches, scalar cap zero excludes precisely those even inputs.
The omitted upper refusal still disagrees for every input >=256 under either
policy, however large the credit.

The API consumes partitions produced by the pinned checker, not arbitrary
untrusted receipts. Unsupported artifacts fail in that producer; no positive
decision follows from missing evidence. This deterministic example does not
reduce multiple alternative continuations to a single vector or establish
native Idol performance. The attributed cost axes are logical events.
`budget_replay.py` compares the query to monitored VM observations and tests
invalid weights and a non-identical affine pair with one agreeing point.
