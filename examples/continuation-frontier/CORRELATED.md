# Exact cross-call credit, with a checkable correlation

Component bounds are not generally additive as *least* uniform bounds. Adding
the separate maxima is sound for additive costs but assumes peaks can occur
together. Instead use the ordered legs' verified same-input regions and each
leg's input transfer to a common source value. These are derived summaries
of the same obligations, not additional semantic authority.

For integer x=2k+r, a transfer (s,b) maps x to 2(k+s)+(r xor b).
The inverse image of a leg cell subtracts s from its quotient endpoints
and xors its parity with b. Intersect successively with the accumulating
cells over x. Disjoint total leg partitions pull back to disjoint total
partitions of the source and their common refinement is disjoint and total.
Induction over the ordered legs: an unequal ordered observation at any
position makes the tuple unequal; otherwise the additive cost difference
is the sum. Unchanged wrapper steps cancel only when the wrapper and its
argument transfer are matched. Thus maximizing after refinement produces the
exact uniform budget; an attaining cell supplies a concrete witness.

On the pinned CPython cut, compare the same wrapper with two old callees
against two replacements. At x and x xor 1 both calls are exterior or both
interior, with opposite parity. The interior delta is (-2,-2,1) in logical
(opcodes, conditional branches, arithmetic operations); exterior delta is
zero. Arithmetic credit falls from the independent-sum bound 2 to exact
1. Weighted credit is max(0,w_arithmetic-2*w_branch-2*w_opcode) rather
than separately maximizing each call. At weights (1,1,2), that is 0
instead of 2. Using x twice restores both 2-unit bounds; a nonzero
quotient shift exercises different interval preimages. An omitted upper
refusal still differs for x>=256, irrespective of budget. Returning the
same tuple while evaluating legs in reverse order is not accepted under
the ordered call contract.

The optimized gate monitors 2,602 real wrapper calls, checks each callee
argument/order via frame profiles and compares instruction offsets, ordered
returns and the resulting cost difference. 4,096 exact weight controls
exercise the same composed regions without further execution. This is
not a native timing result, nor a proof covering arbitrary effects,
short-circuiting, unsupported transfers, or physical resource failures.
For a consumer without a checked correlation, retain an independently
sound bound or decline the tighter claim. The generic prototype refines
by pairwise intersection; it makes no claim of optimal indexing or safety
for untrusted region producers.
