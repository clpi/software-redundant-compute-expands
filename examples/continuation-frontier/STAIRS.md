# Bivariate continuation credit

This specializes the **intersection** of signed replacement thresholds at
exactly two named axes. It does not accelerate the **addition** of two
Pareto profiles or extrapolate to three dimensions. A different resolution,
objective axis definition or observable exit changes the input contract.

A row's sorted minimal signed pairs (x,y) form a decreasing staircase:
before its first x no finite y succeeds; at any other x the ordinate of the
last event at or before x is the minimum successful y. For (A \cap B)
the minimum y is the maximum of these two heights, using an absent
height as infinity. Process both coordinate updates before emitting at
a shared x. Every reported event strictly drops that maximum; every
finite drop is necessary and is emitted. This establishes preservation
of the full upward-closed set (not merely some sampled weightings).
The empty obligation set is true; an obligation with no same-exit
replacement is false. No finite sentinel substitutes for infinity.

Every output event comes from an input event. Two already normalized
lists merge in O(|A|+|B|). If M counts all translated leaf events,
a balanced tree intersects k obligations in O(M log k) event work
after leaf normalization and excluding witness materialization.
A changed leaf constructs only its ancestor envelopes, not the other
branches. One changed ancestor can still have linear output; this is
not a logarithmic work claim in M. Bigger axes still use the original
general finite method. A monotone append of additional obligations
can only shrink the satisfying credit set; a replacement can either
shrink or enlarge it. These are views of versioned required exits,
not permission to rewrite history or to match multiple different exits.

A failing root has a failing child; a deterministic descent returns a
single actual exit and budget that the incumbent fits and the replacement
does not. Successful queries can stop at root membership or emit each
obligation's same-exit path cost; emitted witness cost is accounted
separately. Stable exact costs and exits are assumed, not inferred.

Run `python3 -W error stairs_replay.py` for the independent direct
quantifier, the original general checker, a Cartesian baseline already
using a two-dimensional normalization, retained-root replay, and timings.
No native execution, outside incumbent timing, or formal kernel proof
is claimed. General fallback remains unmodified.
