# Continuation-sensitive Pareto composition

**Scope.** Reference implementation, constructive argument and replay of a
finite graph projection. Not a second source of truth, production Idol
admission, Lean kernel proof, novelty claim about semirings, or all-software
optimum. Run `sh examples/continuation-frontier/check.sh` (Python 3.10+,
standard library). All workloads are public synthetic definitions and bytes,
generated from fixed seeds. No compiler repository, private fixture, or
runtime service is needed.

## The mathematical contract

A boundary id names an exact residual state of the canonical contract: all
facts relevant to future feasibility, effects, order and cost. Ordered state
transitions come from a fixed graph cut. Optional observations, permissions,
host state, shared setup and effect order belong in that id when relevant.
Endpoint identity is not inferred from equal output bytes or equal hashes.
No claim about finding the coarsest sound state ids from arbitrary source.

For a finite list of stages, an entry/exit cell maps a reachable cost vector
to one witnessed ordered path. A vector is minimized componentwise; costs are
nonnegative integers with a run-specific finite list of named axes and
additive along transitions **after** residual state has captured context.
Infeasible is an empty cell; feasible zero is not empty. Peak/transient
resource interactions need an explicit monotone cost algebra or extra state;
they are not licensed by the present additive theorem.

**Composition.** For every compatible seam state (s), add the vectors of
both cells and concatenate their witnesses, then take the union and the
Pareto minima. If (a) dominates (b) in one cell then (a+c) dominates
(b+c) for every compatible continuation (c); pruning within a cell is
therefore exact. Dropping the seam before pruning is not safe. By induction
on any decomposition of a finite ordered stage list, the root gives the
same cost sets as enumerating all valid whole paths. Follow the children of
the immutable witness rope to obtain an executable ordered path. Reparenting
the tree preserves cost sets; the witness tie policy uses lexicographic
action sequences within this one-action-per-stage reference. Stable action
IDs and complete boundary bindings are obligations of the producer.

**Exact replacement across distinct states.** Let (P_g) and (Q_g) name
two continuations' cost fronts at observable exit (g). Prefix costs are (u)
and (v); signed available credit is (delta=v-u). Replace (Q) by (P)
without shrinking this region's exit-wise attainable budget set iff

```
for every g and y in Q_g:
    exists x in P_g such that x - y <= delta componentwise
```

It suffices to check Pareto points because every finite feasible exit cost has
a minimal one below it. If the statement holds, for each budget fitting
(v+y), (u+x) fits the same budget at the same exit and may run any legal
suffix from there. If it fails at (g,y), the context asking for exit (g)
under the exact budget (v+y) distinguishes the two. This proves necessity and
sufficiency for the declared exit/budget queries. A larger unread graph is
not certified unless its additional behavior is captured at those exits.

For reusable all-budget certificates, take the componentwise maximum of one
difference vector from each requirement (g,y), then keep the Pareto minima
of those maxima. The satisfying deltas are precisely the upward closure of
this antichain: a vector is feasible iff it bounds at least one chosen
difference for each requirement, equivalent to bounding the maximum of some
choice tuple. A failed query returns a concrete exit/budget and the original
witness cost. A successful threshold stores one witness for every distinct
requirement. No Q exits gives the empty conjunction (every delta); a missing P
exit with a Q obligation gives the empty disjunction (no delta). Negative
credits represent a possible replacement despite a worse prefix on a
particular axis. A single weighted ranking does not represent this set.

**Incremental construction.** The root is a persistent tree of interval
profiles. Replace one leaf by appending a new version reference; keep the old
root and untouched subtrees. The same composition theorem yields cold
equality at every version by induction up the changed branch. This requires
a fixed decomposition and axis/state contract. At most O(log stages) nodes
are recomposed for one leaf; time also depends on local front sizes, which
can be exponential, and equal-cost witness comparison. Publishing a revision
does not undo or retimestamp earlier physical operations. Complete state
discovery, concurrency outside recorded order, and unrestricted search are
not implied by this theorem.

## Controls and matched evidence

- The cheaper prefix followed by the isolated cheaper consumer costs (10,10).
  The locally dearer producer paired with the alternative consumer costs
  (4,4). A (3,3) output with the wrong order has a distinct endpoint and
  cannot qualify the requested answer.
- The generalized CRC-64/XZ subcase executes orthogonal semantics and placement:
  3 reads / 24 bytes, or 1 read / 32 bytes; the latter is lost by additive
  pre-pruning. Move the exact same bodies and 1 read / 24 bytes is now optimal.
  See [the independent range oracle](crc/README.md).
- The joint model is falsifiable independently: a Cartesian path enumerator
  validates every root frontier and emitted ordered witness; an independent
  Cartesian assignment enumerator validates signed-credit antichains;
  rejected credit queries return independently verified countercontexts.
- Existing prior art (not beaten as engines): [Martins, multicriteria
  shortest paths](https://doi.org/10.1016/0377-2217(84)90077-8);
  [Baccelli et al., Synchronization and Linearity](https://www.rocq.inria.fr/metalau/cohen/SED/book-online.html)
  for residuation; [Sun, Zhang and Ni, e-graphs as
  circuits](https://arxiv.org/abs/2408.17042) for structural extraction.
  The concrete synthesis is exact exit-wise replacement credits plus
  persistent compositional witnesses and a matched physical qualification
  example. It does not claim to have matched exact e-graph extraction or
  production range coalescing throughput on their own workloads.
