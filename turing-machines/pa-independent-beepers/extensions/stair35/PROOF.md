# Handwritten proof of Stair-35

The result concerns precisely [the literal chart](table.txt) and
[its single marked arm](marked.tsv). This is not a Lean or Rocq
certification of this machine. The proof uses two public mathematical
results, identified in §3; no other machine or tape is needed to
interpret this chart.

## 1. Physical model and cut law

`N=(0,1)`, `S=(0,-1)`, `E=(1,0)`, `W=(-1,0)`. The tape is
`Z²`, without wrap or boundary. A field such as `4W6` in row `i`,
column `j`, means: in state `i` reading ink `j`, write ink `4`,
move west one square, and enter state `6`. Only `(i,j)=(1,0)`
marks. The HEAD and all cells begin at the blank configuration stated
in the [README](README.md).

| Number | Name | Intended physical use |
|---:|---|---|
| 0 | G | Blank |
| 1 | X | One unit of column height |
| 2 | U | Ordinary floor of a built column |
| 3 | O | Unspent ordinary coupon |
| 4 | J | Selected or pending floor; inert alias of U at a cut |
| 5 | K | Held source floor |
| 6 | M | One held source height unit |
| 7 | R | Coupon assigned to the restart growth path |

The rows in order are ENTRY, BASE, CLIMB, LOWER, LEDGE, SOURCE, WEST,
NEXT, DOWN, PULSE, PUSH_TOP, COLOR.

Let a *settled cut* have ENTRY scanning actual blank immediately to
the right of a finite row of columns on floor y=0. All cells outside
the columns are blank. Each column has U or J at its floor and h
consecutive X cells above it, encoding h. At a cut there is no held K
or M, and no O or R. J at this boundary has exactly the same height
meaning as U. The initial empty configuration also carries this entry
condition. The same proof works translated in the plane and permits
arbitrary below-floor ink, which is never read.

The exact cut law, where width is physical and columns are ordered
west to east, is as follows:

1. From blank the first settled word is `(0,1)`, with one mark.
2. For nonempty all-zero word `0^ζ`, the next physical word is
   `(0,1,2,…,ζ+1)`, with one mark. Its left edge is one square
   farther west.
3. For a word `Y 0^z` with last digit c>0 in Y, replace that c by c−1,
   obtaining Y⁻. Find the closest earlier digit strictly less than c,
   with an implicit older zero if necessary. Let B be the suffix of
   Y⁻ strictly to its right. Append the first z+1 whole digits of
   `BBBB⋯` to Y⁻. This cut does not mark and leaves the left edge
   unchanged.

In all cases the right boundary head advances exactly one square
from cut to cut. A “whole digit” here includes its floor and all its
height units; it is not an arbitrary partial final height.

## 2. Why the literal rows implement the law

**Accounting for the coupon and selecting the donor.** ENTRY on G
puts down one real O at that square and moves west to BASE. BASE
normalizes any J floor it tests and climbs its X shaft. At the first
genuine blank above it CLIMB turns downward into LOWER. For height
zero this lands on the actual U floor; LOWER converts that floor
to O and tests the next column west. For a positive column it lands
on the actual top X and removes that one X. Thus exactly z old zero
floors plus the one new coupon are O when a positive c is found.
The head is then at altitude c of the earlier column immediately
west. LEDGE crosses west exactly those earlier columns with height
at least c. Its first G therefore detects the nearest earlier
strictly lower column, or the exterior if there is none. LEDGE
steps east; SOURCE descends the actual first donor shaft, allowing
a G at its entry if the just-lowered column is the first donor.
SOURCE stamps that floor J and enters ENTRY to its east.

**Paid target and exact ownership.** ENTRY moves east on U. It cleans
every other inert J encountered before the first O, so there is no
dormant J between the newly selected source and the first unspent
coupon. ENTRY on that O actually grants one target, with floor J,
and goes west into WEST. WEST then reaches the first source J
along the intervening U corridor and makes it K. Nothing assumes a
voucher or a target outside the written bank.

**One physical pulse per true unit.** On the first true X of the
source, NEXT creates the unique M there and goes down. DOWN reaches
the actual held K, then PULSE moves east through the U corridor to
the actual authorized J. PUSH_TOP climbs its already published X
units and writes exactly one new X on the first true G. DOWN returns
to the target J floor, and WEST then reaches the one held K.
CLIMB climbs the source, repays the exact M to X, and moves north to
NEXT. This invariant iterates at each true source unit. Upon its
first genuine cap G, NEXT descends into SOURCE; SOURCE repays K to
U, advances to the next physical source, and starts the next voucher
walk. Zero units send no pulse. Between distinct pulses there is no
second K, M, or authorized target in this corridor. An exhausted
ENTRY walk stops at the first exterior G. It leaves only an inert
source J and no held K, M, or unspent O. ENTRY on that G is the
next cut, not another output of the previous one.

If the shortened word ends at column x and the first donor column is
b, the distance d=x−b+1 is positive. At copy i, source b+i is d
columns west of target x+1+i. Thus it has already been built: for
i≥d it is the completed copy i−d. This proves the exact periodic FIFO
law even when the source enters the newly published columns and even
for a singleton period. It also justifies why one more attempted
source at exhaustion is a true built column whose J can remain inert.

**True restart and the only mark.** If BASE finds the actual exterior G
to the west, it has found no positive column. Its only marked arm
makes a real empty seed J at that exterior, then COLOR colors the
entire actual contiguous O bank R. At its true east exterior it turns
west into SOURCE. SOURCE crosses the real R floors, finds the seed J,
and enters ENTRY at the first R. ENTRY on each R creates a real
target J and starts directly in PUSH_TOP above it, thereby paying one
true extra X *before* borrowing its source. Its neighbor immediately
west is the previously completed column (the seed on the first
grant). The ordinary pulse invariant then copies its h true units.
That output has height h+1, and becomes the neighbor for the next
R. This gives all asserted heights; the seed itself is repaid into
a true retained zero. At exhaustion there is no R, O, K or M. The
same argument on blank starts with the one O made by ENTRY. The
first three literal cuts have words `(0,1)`, `(0,0,0)`, and
`(0,1,2,3,4)` at times 13, 26 and 151.

These routines have genuine finite endpoints and stay on or above
their floor. One can bound each literal cut by a polynomial in
1 plus the old width and maximum height: there are at most width+1
target grants, each with at most the maximum of the old maximum
height and width+1 pulses, and each pulse traverses only this bounded
width/height. The finite-loop verification is formalizable in PA
without assuming that the sequence ever reaches an all-zero word.

## 3. Rank, budget, and infinitely many marks

Use the canonical ordinal notations below ε₀ and the lexically ordered
smoothed canonical word class SF of
[the public Stair-26 proof, §3](../../machines/M26/PROOF.md).
The underlying ordinary normal forms, ordinal rank o, and long
bounded-size plays are those of
[Annanay Kapila, *The 51-state beeper M51*, v1, §§4 and 6](https://hexagonmath.org/pdf/2611.00281v1).
The dependencies used here are mathematical lemmas from those
sources, not their native executions or simulation theorems.
In particular we use the following exact scalar facts.

* Write τ₀=0 and τⱼ₊₁=ω^τⱼ. Smoothing the canonical singleton
  of height k gives `(1,2,…,k)` of rank τₖ₊₁. The size of a word
  is the sum of 1+h over its digits. The smoothed norm Nₛ(α) is
  the size of the smoothed canonical representative of α, and is
  at most the square of its ordinary canonical norm.
* For stripped Y in SF, lower its last digit, choose the same
  nearest-smaller donor as above, and append a periodic prefix
  of weight n+1, clipping a final digit if the exact budget
  requires. The resulting candidate Cₙ(Y) is in SF. Its rank is
  the largest β<o(Y) with Nₛ(β) at most size(Y)+n.
* Appending z zeros adds the finite ordinal z. A split at a zero
  separates the ordinary ordinal sum as in the cited worm rank.
  The bounded-size ordinal play of Kapila's Theorem 6.14, started
  from (j) of size t=j+1, gives strictly descending nonzero αᵢ,
  starting at τⱼ₊₁, of ordinary norm at most t+i, for
  0≤i<2Ψ(j)−t. By Corollary 6.22 and the PA-provably-total
  function classification, Ψ eventually strictly dominates each
  PA-provably total function.

The physical leading zero at each restart is real but does not
change the projected positive word. In a smooth word the first
positive is 1. A subsequent last c>1 therefore has an earlier
smaller digit inside this projection; for c=1 any interior earlier
zero remains the nearest one, and otherwise the real left leading
zero has exactly the location effect of the implicit zero.
Consequently dropping the leading zero gives the same donor and
trailing-zero count. Carry this projection until the terminal
all-zero word, counting the actual physical width rather than using
the projection to choose the next root.

For a positive projected word W=Y 0^z, let M be the weight of the
z+1 whole copied digits. This is precisely C_(M−1)(Y), because the
literal periodic prefix used the entire M with no clipped final
digit. In particular M−1≥z. This proves SF closure, strict rank
descent, and, at each cut, that the result is at least every rank
below o(Y) whose smoothed norm is at most size(W). Its size never
decreases: the change is M−(z+1), the sum of the appended heights.
Positive moves therefore strictly descend in the standard notations
below ε₀, and every battle terminates in the upper theory. The cut
lemma then provides infinitely many actual marked transitions.
This uses arithmetical TI(ε₀), meaning induction for arithmetic
formulas along the standard notation ordering below ε₀.

A stronger pacing fact is needed for the PA lower bound. A cut with
zero increase in size has donor B=(0): any longer donor begins
with an old digit at least c>0, and a different singleton is also
positive. Here c=1 with an immediately preceding 0 or the implicit
zero. Write the old rank as β+ω+z by the zero split: the final height
1 contributes the ω term. The new rank is β plus a finite tail.
Thus the CNF prefix containing just terms of exponent at least 2
is unchanged by these zero-growth cuts. Such a cut cannot cross
strictly below an attained marker consisting wholly of those terms.

Fix a mature root of height k. Put j=floor(k/80), t=j+1. For the
above strictly descending αᵢ, write L=t+i and use the successive
markers

```text
ω³ αᵢ + ω² r      for r = 200L, 200L−1, …, 0.
```

Multiplication is on the left. The groups are strictly ordered:
αᵢ≥αᵢ₊₁+1 implies ω³αᵢ≥ω³αᵢ₊₁+ω³, more than any finite
ω² reserve. Each marker is a nonzero limit with no CNF exponent
below 2. Its budget is at most U(L)=49L²+1000L. To see the bound
on the leading part, left multiplication by ω³ replaces each
positive finite exponent e by 3+e, increasing its canonical
exponent block by at most three height-one letters of total
weight 6. Infinite e is unchanged; an original finite unit becomes
one ω³ term of cost at most 7 including its separator. Thus ordinary
norm at most L becomes at most 7L before smoothing. The smoothed
bound on this leading part is 49L². For each appended ω² term the
literal suffix block `(0,1,1)` adds weight 5 and needs no smoothing.
The initial root of size k(k+3)/2 affords U(t) for large k, and its
rank τₖ₊₁ lies above the first marker: for large j the leading
ω³τⱼ₊₁ equals τⱼ₊₁, and even with the reserve the marker is below
τⱼ₊₂.

At the first crossing below a current marker A, stripping the
input's finite zeros leaves rank at least A, since A is a limit.
The next marker A′<A, if funded, is eligible for the capped optimum.
Therefore that cut leaves rank at least A′ and does not skip it.
Also crossing below A cannot be a zero-growth cut as proved above.
The 200L within-group crossings are all distinct actual dispatches,
each purchasing at least one unit of size. Since
200L≥U(L+1)−U(L)=98L+1049 for L≥11, they fund the next group before
the boundary crossing. This induction proves at least Ψ(j)
actual positive dispatches before the terminal zero word for all
sufficiently large k (the number 2Ψ(j)−t of groups is then at least
Ψ(j)). No unchanged literal clock from either cited machine is asserted.

Finally, physical word width increases by one at every positive
cut and by two at a restart. The terminal width is therefore at
least that many real dispatches and the next marked transition's
literal time is at least that width. The root height k in the
preceding battle bounds the chronological mark index up to an
absolute startup constant, since k is one plus the previous
terminal width. In particular, for these sufficiently late marks
their indices are ≤80(j+1)+2. For any PA-provably total f, taking
its finite maximum over this range gives a PA-provably total
function of j; Ψ(j) eventually strictly dominates this maximum.
Thus the actual n-th mark time eventually strictly dominates
f(n). If PA proved infinitely many literal marks, the search for
the n-th one would itself be PA-provably total, a contradiction.

The negation of infinite marking is a false Σ₂ sentence. Its
nonprovability in PA follows assuming Σ₂-soundness. None of these
unbounded conclusions relies on the checked lengths in the replay.
