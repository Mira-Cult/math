# Tight rank order for separating two order-incompatible monomials

This supplement to the [product separator](order.md#separating-two-products) for [order-only preservation](../README.md#order-only-preservation) shows that its rank bound has optimal order in the two marker counts. The [conversion lower bound](rank.md) treats the distinct question of rank as a function of the ordinary rank of a monotone language.

**Theorem.** Fix integers t≥1, n≥2, m=3t−1. There are two monomials U,V with m,n markers respectively, over six predicates, such that no u in U is pointwise below any v in V, yet every predicate-positive FO²[<] separator has quantifier rank at least t(n−1)/2. The same holds for the upward closure of U versus the downward closure of V. Each gap in each original monomial allows a single letter, repeated arbitrarily often.

## A directed graph for the lower bound

Write U = $`A_0^* a_1 A_1^* \cdots a_m A_m^*`$ and $`V=B_0^* b_1 B_1^* \cdots b_n B_n^*`$. Here A_i and B_j denote single letters. Say a row letter and a column letter are compatible when the former is included in the latter. Assume all gap-gap pairs are compatible and all marker-marker pairs incompatible. Define a vertex (i,j) for 1≤i≤m and 1≤j≤n, interpreted as saying that b_j strictly precedes a_i in a simultaneous placement of the markers. Add boundary vertices (i,0),(i,n+1) for 1≤i≤m and (0,j),(m+1,j) for 1≤j≤n. The left and bottom boundaries serve as sources. The right and top boundaries serve as sinks. Only the following directed edges occur.

* Internal steps (i,j)→(i+1,j) and (i,j)→(i,j−1) within the interior are free.
* For 1≤i≤m and 0≤j≤n, include (i,j)→(i,j+1) if a_i and B_j are incompatible.
* For 1≤j≤n and 0≤i≤m, include (i+1,j)→(i,j) if A_i and b_j are incompatible.

The left boundary j=0 and bottom boundary i=m+1 are interpreted as true, and the right boundary j=n+1 and top boundary i=0 as false. In an aligned pair of comparable words, no markers coincide. Consequently all edges preserve truth, as a marker that cannot lie in a gap must cross its next boundary. In particular a source-to-sink path precludes any comparable pair.

Charge one per uninterrupted run of steps to the right, and one per uninterrupted run of steps up. Equivalently add a cost-one edge spanning any nonempty such run in either one direction. Let D denote the minimum source-to-sink cost, or infinity if there is no path. The key observation is that every positive separator has rank at least D/2. For D infinite this means there is no separator.

## The positive game for rank R with 2R<D

Assume R≥1 and fill all gaps in both monomials with K=4R+4 copies of their prescribed letters to get words u,v. Let α_i,β_j be their marker positions, numbered from one. Put β₀=0 and β_{n+1}=|v|+1, with analogous α sentinels. Call an interior vertex red at level r if its distance from a source is at most r, and blue if its distance to a sink is at most r. These two sets are disjoint for 0≤r≤R. In row i the red vertices form an initial segment of columns through L_i(r) and the blue ones a final segment starting at H_i(r)+1. Empty segments give L_i(r)=0 and H_i(r)=n. Thus L_i(r)≤H_i(r), with both bounds nondecreasing in i by the free edges. Put L₀(r)=0 and H_{m+1}(r)=n.

For 1≤r≤R there is always a gap B_j compatible with a_i for some

    L_i(r−1) ≤ j ≤ L_i(r).

Otherwise a single rightward run starting at the red frontier for level r−1, or at the left source if that frontier is zero, would cross the level-r frontier or reach the sink. The dual assertion holds for H_i(r)≤j≤H_i(r−1), by running the argument from the sink backwards.

Call positions x of u and y of v related at level r if their letters are compatible, their respective numbers of preceding and following positions agree after each is truncated at r, and

    x < α_i−r  or  y > β_j+r    for each red (i,j) at level r,
    x > α_i+r  or  y < β_j−r    for each blue (i,j) at level r.

These relations decrease with r. From a related pair at level r≥1 one may select any position on either side and receive a matching position on the other side in the same relative order, with the new pair related at r−1. The same statement holds for an initial choice made strictly before the virtual pair x=|u|+1, y=|v|+1. These virtual positions have no letter requirement. They satisfy the displayed inequalities, and copying distances from either end works just as for real positions.

Here is the construction for x′<x. If x′ has fewer than r−1 predecessors or successors, answer at the same distance from that end of v. This gives y′<y by truncation at r (or because the anchor is virtual). Both letters are gap letters, and the displayed inequalities at r−1 hold since the endpoint gaps have length K. Otherwise take i maximal with α_i≤x′+r−1, using i=0 if no such marker exists. When x′ is a marker it is a_i. Choose j in [L_i(r−1),L_i(r)] with B_j compatible with a_i in that case. When x′ lies in a gap take j=L_i(r−1). Answer at

    y′ = β_j+r.

This lies in gap B_j and has at least r−1 positions on either side. If j>0, then i≥1, (i,j) is red at level r and x>x′≥α_i−(r−1), so y>β_j+r. If j=0 then x>x′≥r implies y>r by the endpoint condition. Thus y′<y.

For each red (p,q) at level r−1 with x′≥α_p−(r−1), we have p≤i and q≤L_i(r−1)≤j, giving y′>β_q+(r−1). For each blue (p,q) at level r−1 with x′≤α_p+(r−1), we have p≥i since successive markers are more than 2R apart. Thus

    q > H_p(r−1) ≥ L_p(r) ≥ L_i(r) ≥ j,

where the middle inequality follows from level-r disjointness and H_p(r−1)≥H_p(r). Hence y′<β_q−(r−1) by the length of the gaps. The new pair is related as claimed.

For x′>x the construction is symmetric under reversal of both words. Reversal sends (i,j) to (m+1−i,n+1−j) and reverses all edges, exchanging red and blue. It exchanges the two displayed inequalities and also exchanges the endpoint conditions. For a selection in v instead, exchange the two words and transpose the compatibility relation. The transposed graph reverses all edges and exchanges the two colors, so the same proof applies. For the transpose one only needs the abstract compatibility matrix. The responding side still has compatible gap letters and incompatible markers. An equality move simply keeps the related pair at the lower level.

These responses imply that every positive two-variable sentence of rank at most R true on u is true on v. Indeed in a quantifier move at most one position stays fixed. Use its related pair as anchor, or the virtual pair when none stays fixed. For an existential move select in u and for a universal move select in v. Structural order comparisons are preserved and inclusion of letters preserves the unary atoms. The assertion follows by induction on formulas. This proves the observation for R≥1. At rank zero no label distinguishes any two words by a sentence.

## A fixed alphabet requiring high cost

Use the six predicates l,u,g,f,a,z. Row markers are singleton letters {l},{u},{g}. From bottom to top there are t active pairs of rows, each a lower row l followed by an upper row u, with a gate row g between successive pairs. Thus the bottom row is l and the top row is u. The row gap letters are as follows.

* A_m and the gap above each gate are {f}.
* Each gap between the two rows of an active pair is {a}.
* A₀ and the gap below each gate are {z}.

Column marker b_j contains f exactly if j≠1 and z exactly if j≠n and contains no other predicate. Thus a step up through a gap labeled {f} is possible only at j=1, through {z} only at j=n and through {a} at any j. For j=0,n the column gap B_j is the full six-predicate set. For 1≤j<n it is the full set with l removed for odd j or u removed for even j. Therefore horizontal advances inside an active pair are possible in alternating rows only. No rightward run has length greater than one. All gap pairs are compatible and no marker pairs are compatible, as required.

A source-to-sink path exists. Enter the bottom pair at j=1 and alternate the active rows as needed to advance to j=n, moving between those rows by an upward or downward step. Leave the pair through the gap above it at j=n. At a gate move left freely to j=1 and enter the next pair. After the last pair the path exits at the top. Conversely, no path starts with a rightward step from the left boundary or ends with one at the right boundary. To go from bottom to top a path must enter each active pair from below at j=1 and exit it above at j=n. Between first entry and first such exit for each pair are at least n−1 rightward steps, with these portions disjoint for successive pairs. Each costs one. Hence D≥t(n−1), as claimed.
