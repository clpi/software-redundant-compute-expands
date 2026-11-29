# Exact coalesced CRC acquisition: a joint observer/physical projection

Standalone Python reference and independent finite checker, November 29, 2026.
This is not an Idol compilation, a GitHub landing, a measured network backend,
or a claim to have exceeded Arrow or any other native production implementation.
Related implementation context (not an execution premise):

## Contract
The old observer and requested observer are affine combinations of independent
latent whole-body polynomial residues over R=GF(2)[x]/M. Constants are accounted
for outside the homogeneous solve. Physical storage binds each body to one
immutable object/range; bodies are disjoint, positive-length, and indivisible
as observations. Partial body bytes, checksums of subsets, inter-object range
requests, concurrent latency, version changes, and nonadditive service charges
are outside this contract. Transfers over gaps cost bytes. Every request has a
per-object maximum span. Each objective is minimized: request count and bytes
transferred. Offsets and weights in the replay are nonnegative exact integers.
A materialized witness is one executable range list per Pareto point, not the
enumeration of every equal-cost witness. Source content is kept immutable
through the temporary-file replay; no service snapshot mechanism is claimed.

## Correctness argument and limits
1. On an unread set U, recovery is possible exactly when ker(A|U) is contained
   in ker(B|U). Sufficiency: B descends to the image ideal (g) of A. An
   R-linear map from (g) to R sends g to an element annihilated by M/g, hence
   to a multiple of g, say tg. Therefore tA=B on U. Necessity is immediate;
   for a resolver that receives only the old observer, two inputs differing
   by any kernel vector have identical input observations. This is the exact
   universal independent-residue model, not a necessity claim about ranges
   with known or correlated content. The CRC-file fixtures use bodies >=8 bytes.
2. Each equation t*a[i]=b[i] gives either no solution or a polynomial
   congruence via extended gcd; all nonempty finite intersections of the
   distinct congruences are constructed by induction. For every feasible
   physical plan, intersect the equations of its unread bodies. Its resulting
   congruence class has a witness multiplier that works on all unread bodies.
   The candidate's mandatory set is thus contained in the plan's fully read
   set. Removing strict supersets of mandatory sets is safe: a physical cover
   of a superset is still a charged and legal cover of a subset. Removing
   sets by cost before physical pricing is not safe (real-file control).
3. For any cover on one object, take a request covering the first remaining
   required body, assign all consecutively covered remaining bodies to that
   request, and trim it to those endpoints. Repeat. Trimming preserves cap
   and cannot increase bytes; unused calls can be dropped. This proves every
   nondominated cost has a consecutive-group witness, including overscan.
4. For exact t calls and j required bodies, the last call begins at body
   i+1. Thus DP[t,j] = end[j] + min(DP[t-1,i] - start[i+1]) over all i<j
   where span<=cap. Sorted disjoint endpoints make eligibility a sliding
   window; a deque discards candidates no better than a later candidate
   (which expires no sooner). DP with all rows costs O(k^2) per object,
   before composing distinct-object or distinct-CRT candidates. Path
   emission costs at least the number of emitted ranges.
5. For a pinned scalar p*calls+q*bytes, use one DP with queue key
   (old_score - q*start, old_calls, old_bytes - start), then add
   (p+q*end, 1, end). The lexicographic tie uses fewer calls then fewer
   bytes, even when one or both weights are zero. A right append on a
   fixed mandatory ordered stream changes only the new DP entry; every
   candidate is inserted and removed at most once. O(k) total/amortized
   O(1) update, O(k) retained cost/predecessors, historical prefix lookups
   O(1), path enumeration linear in its output. A reweight, a placement
   revision, or a changed mandatory/observer partition is a different input,
   not an append-only cache hit. Distinct objects compose by Pareto sum for
   the full vector or independent scalar minima for pinned linear prices.
6. Coalescing is prior art; see Apache Arrow's Parquet GetReadRanges and
   cache options: https://arrow.apache.org/docs/cpp/api/formats.html .
   compare.py uses a stand-alone forward greedy hole-threshold sweep with
   the same cap, not a run of Arrow. A linear price does not replace the
   full Pareto front; equal gaps and capped partitions may leave attainable
   nondominated points out of a threshold search.

## Replay
  python -W error replay.py
  python -W error compare.py
No packages beyond the Python standard library. The independently derived oracle
enumerates all endpoint-bounded physical request footprints and calculates binary
rank directly over unread bodies, not using CRT or interval DP. Real local-file
tests execute os.pread for each emitted range and check reconstructed CRC-64/XZ
using an independent table-driven byte pass over the target logical stream.
Timings are Python planning only, with separately identified matched work. No
storage-backend timing, remote requests, threat resistance, authenticated proof,
native compiler run or machine-checked theorem is asserted.
