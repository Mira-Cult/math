# Stair-34: one held root shaft on the unwrapped square lattice

This is a fully blank-start 34-arm, 11-state, 7-ink machine. It is a
different literal chart and arithmetic cut law from the 35-arm
smoothed-staircase machine. One head moves one cardinal square per
defined instruction. The initial state is ENTRY at (0,0); ink 0 is real
blank throughout Z² except where written. No free prepared graphics,
rails, ordinary tape, timing observer, or periodic topology are used.
The sole marked arm is numeric (1,0), BASE reading actual blank.
Events are timestamped before the marked step, with the initial
configuration at time 0.

The literal seven-slot chart SHA256 is
`e271d19f765bc23061e98b2473a35aea39276feceeae8018984d1a416f47b22a`.
`python3 -B source.py` emits the chart to stdout and mark to stderr.
The exact [literal chart](table.txt) and [mark](marked.tsv) are supplied.
`sha256sum -c SHA256SUMS && python3 -B replay.py` checks the chart
directly, with no dependencies on any other directory.

## I. Physical invariant and matched cut law

The inks G,X,U,O,J,K,M have IDs 0,…,6. In that order the columns
of each row are read inks. A slot such as `4W6` writes ink 4,
moves west by one square, and enters state 6. The row names in
order are ENTRY, BASE, CLIMB, LOWER, LEDGE, SOURCE, WEST, NEXT,
DOWN, PULSE and PUSH_TOP. North increases the second coordinate;
east increases the first. G is genuine blank; a column
has a floor U or (dormant) J and h consecutive X at positive heights.
O is a paid unspent coupon, K a held floor, and M the single held
ordinary height tooth. A settled cut means ENTRY reading the first
blank square east of the contiguous floor. All of each live column
lies on or above that floor and shifts, if any, are only horizontal.
At a normal settled positive cut the floor is U/J and there is no
K/M/O. At a settled restart there is one K at the oldest positive
root and every floor to its right is U of height zero; there is no
M/O/J. The sole retained K is a representation of that actual root
floor, not an extra active source admitted to the ordinary path.

For any current nonzero word write it as Y 0^z, with c>0 at the right
end of Y. Lower c to c−1 to obtain Y⁻, take the suffix B after the
nearest strictly smaller earlier digit (using the real older
exterior as the implicit zero if absent), then append the first
z+1 complete digits of BBB⋯. This is exactly the old positive
cut law; there is no mark. A positive cut advances the right
boundary head one square and increases actual width by one.

At an all-zero word of true width ζ, the next cut makes the physical
word `(k,0^(k+1))` with k=ζ+1, at a left edge one square farther west.
The single marked transition is at the genuine western exterior.
The head is two squares east of its previous right boundary and
width increases by three. Blank has ζ=0 for this purpose, so the
first word is (1,0,0) with no externally supplied column.

### Ordinary source, target and cap test

ENTRY/G creates one O and goes west. BASE scans the rightmost
column via CLIMB; a J is normalized on the floor before checking
height. When the climber returning from the first G finds true
U immediately below, that zero column becomes O and BASE moves
west. The first actual positive is lowered precisely once by
LOWER/X; LEDGE tests height c while going west until a truly
shorter column (or left exterior). SOURCE goes east from that
threshold via LEDGE, down the selected next shaft, stamps J and
enters ENTRY to its east. The height at the chosen column can
differ from the old staircase bounds: only its true contour at
altitude c is queried, so arbitrary heights do not invalidate
this proof. An ordinary post-restart cut first repays physical K
to U at BASE/K; this is at the unique oldest positive after the
actual trailing zeros. Therefore no prefabricated K survives to
coexist with a newly held source.

ENTRY moves east on U, cleaning intermediate dormant J, and
changes exactly the first real O to a pending target J. WEST
finds the sole current source J along the now U corridor, changes
it to K, and goes to its first genuine height test. A real next X
becomes M; DOWN goes to K, PULSE goes east to J, and PUSH_TOP
appends one real X at the target's first blank. DOWN from the
target floor J and WEST then return to K.

**The shared return is WEST/K → north into PUSH_TOP in both
phases.** Here, on an ordinary return, traversing actual X must
first hit the held M, not G. PUSH_TOP/M repays M to X and moves
north into NEXT. On the true end NEXT/G descends, SOURCE repays K
to U and goes on to the next source. The new producer does not
pollute the positive return: in the ordinary case PULSE reaches
the authorized J before any unspent O or exterior G. Positive
target startup from J never sees M in the target shaft. At
exhaustion no K or M survives, and the last inert J may remain as
a normal alias.

If the shortened word ends at x and the donor starts at b, target
x+1+i receives actual source b+i, which is always d=x−b+1≥1
columns older. After the initial d sources, the physical sources
are prior publications, proving exact periodic copying without
a precomputed template or unsettled reference.

### Restart: no colored bank and no fabricated return marker

When there is no positive, BASE has authored O over exactly the
whole old zero word plus one extra O. At real G it marks, writes
one actual root floor K on its own square, and moves east into
PULSE. Every PULSE/O converts the next actual unspent coupon to
U and moves west into WEST. The path to K is only already paid
U. This K return has **no M anywhere**, so the very same
upward PUSH_TOP reaches real G, raises this one root by one X,
and goes down. DOWN/K turns east to PULSE. This pays one height
per coupon, in order, with a constant single root and no colored
R bank or per-target owner. At the actual exterior PULSE/G
writes **one real trailing zero floor U**, steps east, and
enters ENTRY on the next real blank. That contiguous extra floor
matters: an empty gap would cause the next backward collector to
announce a false terminal before reaching the actual root.
The sole K remains in the real word. Its physical normalization
at the next BASE/K is already charged above.

The old four R/recolor arms are removed; the new PULSE/O,
PULSE/G and BASE/K are charged. The old CLIMB/M is moved to
PUSH_TOP/M and the actual WEST/K coalesces the climb without a
new arm. The marked BASE/G is reused with the new lawful action.
Thus 35−4+3=34, with an actual changed trace. A single cut is
PA-provably finite by induction on the finite coupons, source
height, and distances. Each loop has a real finite owner or
boundary; the proof does not rely on a terminating battle.

## II. Ordinal proof with a fixed eight-crossing reserve

No smoothing or slope-one hypothesis is needed. Use ordinary
canonical NF words and rank o below ε₀ from
[Kapila, *The 51-state beeper M51*, v1](https://hexagonmath.org/pdf/2611.00281v1),
specifically the canonical formulas and norm in Lemmas 6.4–6.5,
closure in Lemmas 6.8–6.9, exact capped optimum Proposition 6.12,
and descending budgeted plays and growth from Theorem 6.14 and
Corollary 6.22. This uses those mathematical results, not any
simulation result about M51. Write τ₀=0, τᵢ₊₁=ω^τᵢ. The
canonical root (k) followed by k+1 real zeros is NF with
rank τₖ₊₁+(k+1) and exact canonical size 2k+2.

A positive cut on W=Y 0^z writes weight M′ in its z+1 full copied
digits, so the result is exactly C_(M′−1)(Y) in the bare
canonical lemma. M′≥z+1. Thus it is NF of smaller rank, and it
dominates every lower rank than o(Y) of canonical norm at most
the current size. The actual size change is M′−(z+1), the sum
of the appended heights. It vanishes only if B=(0), because
a nonsingleton begins at an actual digit ≥c. In this case the
last 1 follows a zero (or the implicit zero), and the NF CNF
formula gives old rank β+ω+z, new rank β plus a finite tail.
The entire CNF prefix of powers of ω with exponent ≥2 is
unchanged by any such zero-growth move. In particular no
zero-growth move crosses strictly below an attained marker
having only exponents ≥2. Every battle eventually ends in a
finite all-zero word by well-foundedness of the standard
notations below ε₀. With the native PA finite-cut proof, PA
plus arithmetical TI(ε₀) proves infinite marking.

For the lower bound let j=floor(k/8), t=j+1 for large k.
Kapila's bounded-size play for the canonical (j) supplies
strictly descending nonzero αᵢ starting at τⱼ₊₁, with norm at
most L=t+i, for 0≤i<2Ψ(j)−t. Use, in order, the nine markers

```text
ω³ αᵢ + ω² r      for r=8,7,…,0.
```

These are whole nonzero limits with no exponent below 2, and
the groups are strictly ordered: αᵢ≥αᵢ₊₁+1 leaves room for
every finite ω² reserve below the next extra ω³. Their ordinary
canonical norm is bounded by U(L)=7L+40. Indeed left
multiplication by ω³ shifts finite positive CNF exponents e
to 3+e, costing at most three extra raised-one digits, of
weight six; it leaves infinite exponents alone. A finite unit
becomes an ω³ block of at most seven units including its
separator. Thus the leading part costs at most 7L. Each
ω² term adds its actual canonical word block `(0,1,1)` of
weight five. The bare root size 2k+2 affords U(t) for
sufficiently large k. Its rank exceeds the initial marker:
for large j, ω³τⱼ₊₁=τⱼ₊₁, and the finite reserve remains
strictly below τⱼ₊₂ ≤ τₖ₊₁.

At the first crossing below any attained marker A, stripping
finitely many trailing zeros in the input cannot go below A
because A is a limit. The next lower marker A′, if funded, is
eligible for the exact capped optimum, so the cut cannot skip
it. Crossing requires positive growth by the CNF-prefix
invariant. The eight internal crossings of each group are
therefore distinct actual positive dispatches, each buying at
least one size unit; they fund the next group by
U(L+1)−U(L)=7. This proves at least Ψ(j) actual positive
dispatches before the terminal zero word for large k. This
comparison is independent of the tape clock and needs no
size-squared smoothing budget.

Every positive dispatch grows actual width by one, every
restart by three. Hence the next actual mark time is at least
the number of positive dispatches through its battle; the
root k for that battle also bounds its chronological mark
index up to an absolute startup constant. For any PA-provably
total f, its finite maximum over indices ≤8(j+1)+2 is again
PA-provably total in j and is eventually strictly dominated
by Ψ(j). The time of the n-th literal mark therefore eventually
strictly dominates f(n). A PA proof of infinite marking would
make the n-th mark search PA-provably total, a contradiction.
The false contrary is Σ₂, so non-provability of that statement
uses the usual arithmetic Σ₂-soundness assumption. No literal
clock equivalence to another chart is claimed.

## III. Reproducibility and exact scope

Cold through 1,001 cuts: 1,658,611 moves, head (1003,0), marks
1 and 50 and all 34 defined arms. True initial cuts at 8, 37, 117
and 578 moves include the actual bare height-five root at 117.
Warm 23,712 translated words through width nine replay the word
law with harmless dormant J and actual below-floor dirt.
A six-zero restart spends seven authenticated ordered O coupons on
the identical K root and grows exactly seven successive real heights.
Deleting the new exterior authority, retained-root normalization,
or the shared old tooth-repayment arm refuses on the true
blank run at raw 7, 15, or 159 respectively. These are finite
tests of the guards, not evidence standing in for the proof above.
The exact compatible-arm relation admits no further distinct static
identification with common read ink on the current chart. This is
not a lower bound for other charts or changed traces.
