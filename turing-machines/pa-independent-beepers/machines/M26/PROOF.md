# Proof: the 26-state staircase beeper

**Model.** A deterministic, two-sided, single tape, alphabet `0,1` with
blank `0`, one left or right move per transition. Use [the literal table](machine.tm), entry **0**, head 0, all cells 0. Mark the **single
transition (row 11, read 0)**. Mark times below are just before executing
that transition, with time 0 the initial configuration. There are 26
working rows and no other control, initialization, halt or observer row.
This is a transition-marked theorem, not a designated-state beeper:
row 11's other arm is essential ordinary work. It makes no minimality
claim.

There are infinitely many marks on this literal blank run. Their times
eventually strictly dominate every PA-provably total function of their
chronological index. In particular PA does not prove that it marks
infinitely often. Non-provability of the false finiteness statement uses
the usual arithmetic soundness premise (here `Σ₂` soundness suffices).
This is the written proof for the literal public table. See also the
[Lean-checked results for that same table](README.md#what-lean-proves).
The written argument uses canonical-worm facts and the Hardy
bound of Annanay Kapila, [*The 51-state beeper M51: every battle ends, and
what Peano Arithmetic can prove about it*](https://hexagonmath.org/pdf/2611.00281v1),
v1, based on Racheline's original 51-state machine. No simulation theorem
for M51 is used to execute or certify this different tape.

## 1. Names and boundary

Use the following historical names, in the literal row order 0–25:

```text
38 1 10 12 13 14 15 16 17 18 22 26 27 28 30 33 35 36 37 0 39 46 48 49 78 79
```

Thus “Q26” below means literal row 11, and “Q38” is the initial row 0. A glyph's first bit is its T
(tag) and its second bit is its V. Write `X=10, U=11, O=01, G=00`.
A chronological word $W=(w_1,\ldots,w_d)\ne()$ has chronological
glyph string $X^{w_1} U X^{w_2}\cdots U X^{w_d}$. Its settled tape at
head $h$ is the *reverse* of that glyph string followed by two actual
$U$'s, starting at $h+2$; outside that interval every bit is zero.
Settling means Q38 at $h$ on bit 0, just reached by Q14/0. The
protected two $U$'s are real tape: in a positive call their first
delimiter implements the implicit older digit 0, with the second
providing its real closing separator. A word's size is
$s(W)=\sum_i(w_i+1)$; the settled tape has $s(W)+1$ occupied
glyphs, even when $W=(0)$. “Smooth” means each rise is at most one,
including from the implicit initial digit 0.

The exact cut law on smooth inputs is:

* For $W=Y0^z$ with last digit $c>0$ in $Y$, put $Y^-$
  for $Y$ with its last digit lowered by one. Let $b<c$ be the
  closest strictly smaller earlier digit, allowing the implicit 0.
  Take the suffix of $Y^-$ strictly after this $b$, call it $B$.
  Append to $Y^-$ the lexicographically largest prefix of the periodic
  digit word $B^\infty$ of cost $z+2$, permitting its last digit
  to be clipped down. This is the usual candidate $C_{z+1}(Y)$.
  The cut produces exactly that word at $h-2$, with **no marks**.
* For $W=0^\zeta$, the settled output at $h$ is the longest
  chronological prefix of $(1,2,3,\ldots)$ of size $\zeta+2$,
  with its last digit clipped if needed. Marks occur exactly at
  local times $2\zeta+13,2\zeta+17$, heads $h+2\zeta+5,h+2\zeta+7$.
* Blank is a separate exact base case, not a prepared empty word
  with two protected $U$'s already present. There are marks at
  $(t,x)=(11,3),(15,5)$, then $W=(0)$ at $(t,h)=(40,0)$.

Here “largest prefix” at digit level includes choosing the next
digit 0 if a final delimiter was actually paid.

## 2. Exact literal implementation

### Opening and collector

At a settled guard, the initial Q38/0 writes the tag 1 at $h$.
Q16/0, Q78/0, Q79/0 then reach Q12 at $h$ without writing any
other nonzero bit; Q12/1→Q13/0 writes the V at $h+1$.
Q14/1→Q10/0→Q48/1 now clears the tag just written, and Q22/1
continues at $h+2$. Thus by time 10 the genuine shelf begins with
one paid $O$ at $h$. On every genuine $U$, Q48/1 clears
its tag, Q22/1 preserves its V, and they advance to the next tag.
With a positive head the first $X$ ends this sweep. With an
all-zero word the sweep consumes exactly $\zeta+1$ original
$U$'s (including the two fixed $U$'s), then reaches genuine
outside tag 0; the entire tape is $O^{\zeta+2}$.
With blank entry (also Q38/0 at 0), the first ten moves are the same
and the sweep instead finds genuine outside tag 0 immediately;
the entire tape is just one $O$.

### Positive comparator and delayed delimiter

On the first real $X$, Q48/1 clears its tag at $e=h+2z+2$.
Q22/0 at $e+1$ changes its V to 1, giving a genuine $O$
rather than already restoring its tag to make $U$. This is a
temporary **one-tag debt**, not an extra paid coupon. Q26 starts at
the next existing tag $e+2$, necessarily 1. Q26/1 and Q27/0
turn remaining $c-1$ head $X$'s to $G$; the genuine next
$U$ takes Q27/1 and Q35/0 to restore its cleared tag. Q36/1
delivers Q28 to the next candidate.

Here is the literal comparison loop; the two-bit scope matters:
the zone to the left of the current separating $U$ contains
$c-1$ available $G$'s at the start of each test of an
older digit. It may have actual $X$'s on either side of that
loan. At Q28, scan the already-tested candidate $G$'s bitwise
to the first tag1 and clear that tag. A new candidate $X$ has
V0. Q30 moves left through actual zeroes until the separating V1;
Q1/1 crosses its tag. Q33/0,Q35/1 skip restored $X$'s to
the left, and Q35/0 restores one loan $G$ to $X$.
Q36,Q37 walk right over the width-two run to the separating
V1 and Q28 resumes. A test match therefore spends precisely one
of the prior $G$'s per candidate $X$.

If a further candidate $X$ arrives after all $c-1$ loans
have been spent, Q33 instead reads V1 on the true earlier separator
(or the initial indebted $O$ at $e$). **It never reads that
separator's tag**: Q33/1 immediately moves right to Q39. Q39's
right sweep preserves ones; on zero it moves right to Q33.
Over a restored $X$ this lands at the next true tag1, so it
continues. At the first tested $G$ to the right of the central
$U$ it instead lands on its V0 and Q33/0 moves back from V
to Q35 at the same $G$. Q35/0 restores that one tested
$G$ to $X$. Q36,Q37 then cross the rest of this digit
to its closing $U$ and start the next candidate. Thus this
true high branch, including **equality**, keeps exactly $c-1$
candidate $G$'s as the new loan, even when the digit has an
arbitrarily long untested $X$ suffix; no other old loan remains.
The new preceding boundary is the old central $U$, farther
to the right. In particular neither the low comparison nor any
chain of highs reaches tag $e$ while it is owed.

If candidate V1 is reached before that high promotion, Q30/1,
Q1/0 restore its closing $U$; then Q0/0,Q1/0 restore the
tested candidate $G$'s to $X$ from right to left. This
lands Q0/1 at the central $U$. The real tested digit
$b<c$ implies $b=c-1$ by smoothness: the next digit
chronologically is at least $c$, including when it is the
head. Hence all left loans are already restored now. If none
of the true preceding digits is low, the protected $UU$'s
present the actual 0 test and close it without reading past
the last V. This is a seek of the nearest strictly smaller
digit, not of the first weakly smaller one.

The word between owed $O$ at $e$ and accepted separator
$U$ at $y$ has only true $X/U$ tags. Q0/1 enters
Q10 at $y$, borrows this $U$ by clearing its tag, and
the backward U copy path Q17,Q18 reaches the rightmost ordinary
$O$, exactly the owed $e$. On that $O$, Q17/1→Q46/0
writes $e.\mathrm T=1$. Q12,Q13 then restore the true
borrowed tag $y$, and stop at Q14 at $y-1$. Thus the
extra borrow has performed exactly the delayed restoration
$O\to U$, with **no** coupon spent, no other tape changes,
and the same genuine next-source head $y-1$. The ordinary
$z+1$ coupons to the left of $e$ are all intact.

### Common two-way copy and exact cutoff

A Q14 on a genuine source V selects the glyph immediately to its
left in source order: for $U$, Q10 makes $O$; for
$X$, Q38/1 makes $G$. The respective backward paths
Q17/Q18 and Q15/Q16 cross true $X/U$'s to the current
publication frontier. Q17/Q18 preserve both bits on the crossing;
in the X path Q15/1 may temporarily clear a true $U$'s V,
but Q49/1→Q38/0 immediately restores it and the left sweep
continues. On the first ordinary $O$, Q46/0 publishes
$U$ for the U path, whereas Q15/1→Q49/0 publishes $X$
for the X path. The forward Q12/Q13 scan starts to the right of
the publication frontier and crosses only tag1 until the unique
borrowed source tag0; it restores that tag and Q14 checks the
next physical glyph. Still-unfilled coupons are never scanned
forward as source marks.

The alternate terminal frontier is a genuine $G$, not an
$O$, with old coupons $O^r$ immediately to its left.
The two backward paths stop on its tag0. For an X, Q16/0 leaves
flag0; for a U, Q18/0 leaves flag1. Q78 probes the V immediately
to the left: if 1, it clears that actual coupon V to make the
new $G$. Q49/0 publishes $X$ in the former gap for
flag0. Q49/1→Q38/0 publishes $U$ there for flag1, then
Q16/1 and Q15/0 traverse left so the same X operation follows
**only if another actual coupon exists**. If the probe sees
the genuine exterior 0, Q79 clears the flag and rejoins the
forward restoration without emitting. The same exterior path
works once the ordinary shelf is exhausted: there is genuine
$G$ with preceding blank0. Nothing writes farther into the
blank, or to the right of the unique borrowed tag in either path.

Publication extends the complete physical $X/U$ string to
the left. The source selection moves one glyph left per iteration,
including restored iterations after coupons run out. It is an exact
FIFO over the initial selected word followed by earlier publications:
appended output becomes later source, not older hidden data. The
ordinary publication morphism is identity (one coupon per output).
Starting left of the accepted separator, the chronological source
period is precisely $X^{b_1}U\cdots X^{b_m}U$, where
$B=(b_1,\ldots,b_m)$ above; the last $U$ of this
period is the restored delimiter at $e$. It is nonempty, so
copying cannot hit the end while a coupon remains. Exactly the
first $z+1$ period glyphs become real output. Together with
the already restored delimiter at $e$, they append a word of
size $z+2$ after $Y^-$. After expenditure, subsequent
source restoration only advances the finite mark, until Q14/0
at the genuine left exterior V0 points Q38 on the real guard
at $h-2$. This proves the positive cut law; none of these
copy actions can enter Q26/0 or Q48/0.

### Authentic restart, and the only marked cluster

At the collector's first genuine outside tag, Q48/0 leaves it
0 and moves right. Let the head of this first mark be $g$, so
the moving $G$ is at $g-1,g$, after the entire
$O$ bank. The following six actual instructions establish the
terminal author, with no dependence on the bank length:

```text
offset  role/read  head−g  effect
   0       26/0       0    mark; temporarily set g=1
   1       10/0      −1    leave the genuine G tag zero
   2       48/1       0    erase the temporary bit; enter Q22 on virgin zero
   3       22/0       1    make the true seed tag at g+1
   4       26/0       2    mark; write the true seed V at g+2
   5       10/1       1    borrow this sole U seed, entering Q17 at g
```

Thus the first mark has precisely the bank's one bits; the second
has just one additional 1, the seed tag at $g+1$. At the
author's entry the tape is $O^r G O$ with the rightmost
$O$ the single borrowed $U$ and no data farther right.
Since the bank is nonempty, the first actual paid publication is
$U$. The terminal FIFO morphism is $f(U)=UX,f(X)=X$.
One initial seed gives successive emitted layers
$UX, UXX, UXXX,\ldots$, exactly clipped after the first
$r$ paid glyphs, including when the last is only the first
glyph of a U image. The remaining finite mark restoration stops
at the real guard $h$; there is no other arm Q26/0. The
seed and first published $U$ are exactly the two rightmost
$U$'s, reestablishing the protected suffix. The remaining
chronological publication is the first $r-1$ glyphs of
$X U XX U XXX\ldots$. This gives the claimed staircase
and size $r$, not an extra leading 0. In the actual blank
base, $r=1$; there are only two protected $U$'s and
no active glyphs, which encodes $(0)$. The short final
restoration gives $t=40$ on this literal base (replay below).

## 3. The arithmetic strength under this exact slope-one law

This section states the comparison independently of any other
native table. Use Kapila v1 §4 and §§6.3–6.10 for the worm rank
$o$ below $\varepsilon_0$, canonical NF words $[[\alpha]]$,
their strict lexical order, ordinary raw truncation closure,
closure of repetitions of the canonical period, and cofinality
of those repetitions below a stripped worm's rank. Here
$\tau_0=0,\tau_{j+1}=\omega^{\tau_j}$;
$o((k))=\tau_{k+1}$ for positive $k$.

For a canonical NF word, fill every rise from $p$ to $a$
(starting implicit $p=0$) with the intervening
$p+1,\ldots,a-1$. Call the result $S(W)$, the image
class $SF$, and the smoothed norm
$N_s(\alpha)=s(S([[\alpha]]))$. Do not identify all smooth
words with $SF$. The exact scalar property needed is
```text
o(C_n(W)) = max { β < o(W) : N_s(β) ≤ s(W)+n }
```
for stripped $W\in SF$.

* **Rank and order.** Smoothing inserts no zeros, so it acts
  separately in each zero-free block. Lowering such a filled
  block by one equals smoothing the lowered block, with one
  extra initial zero iff its original first digit exceeded 1.
  In the latter case the smoothed lowered block begins positive,
  and an extra initial zero contributes no rank. Induction on
  largest digit in the recursive worm definition shows that all
  block exponents, and hence ranks, are unchanged. For strict NF
  lexical order, compare the first differing $a<b$ after a
  common digit $p$ (or implicit 0). If $a<p+1$, the lower
  side differs immediately; otherwise the filled words agree
  through $a$ and the larger side takes $a+1$. On the
  smaller side an actual $a$ just after a smaller $p$ cannot
  then take a larger digit, since its threshold-$a$ recursive
  NF block would start with a zero followed by positive data.
  Proper prefixes remain proper. Thus raw lexical order in
  $SF$ is exactly rank order.
* **Raw truncation and lowering in SF.** A prefix ending at a
  filled ramp rung $u$ is $S(Pu)$ for the original
  prefix $P$; ordinary NF truncation gives $Pu$ in NF.
  If the last rung is lowered below $u$ and no preceding
  inserted rung remains, use ordinary NF truncation directly.
  Otherwise let $t=u-1$ be the retained inserted rung.
  For NF $Pa$ whose last predecessor $p<t<a$, the
  word $Ptv$ is NF for $v\le t$: for $v=0$, use
  ordinary truncation then append zero. For $p=0,v>0$, the
  new zero-free block $tv$ is nonincreasing, and its rank is
  less than the old singleton $a$ by the largest-letter
  bound (after decrement, its exponent is below
  $\tau_{t+1}\le\tau_a$). Older block inequalities
  therefore remain true. For $p>0,v>0$, use the same
  assertion on the decreased last block and use NF order to
  preserve its inequalities with older blocks. This is induction
  on largest digit. The desired filled truncation is exactly
  $S(Ptv)$. This also covers truncating after a genuine
  retained rung, followed by lowering it.
* **Candidate closure and optimum.** A non-singleton original
  canonical donor begins with a digit $\ge c$ after an
  earlier $b<c$. Filling makes the last earlier lower rung
  exactly $c-1$, inserted there if needed; then every
  repeated donor starts from this same base and ends in
  $c-1$. Thus filling any infinite repetition agrees with
  the raw filled donor repetition. For a singleton donor, any
  extra $c-1$ in the lowered prefix is simply the first
  identical digit of its infinite repeat. A clipped raw
  smoothed candidate is therefore a raw truncation/lowering of
  a filled sufficiently long canonical NF repeat, and is in
  $SF$. Any smaller-rank feasible $SF$ word either
  diverges below the lowered prefix or agrees with that prefix.
  In the latter case it cannot first exceed the donor period:
  truncate it at that differing digit. It would place a rank
  strictly below the original word but above all sufficiently
  long actual filled repetitions, contradicting their cofinality.
  Under the exact size budget, the maximal raw period prefix
  is the one that uses every available glyph, lowering the last
  digit if required. This proves the displayed optimum.

A true positive dispatch lowers rank and raises $s$ by one.
Dropping real trailing zeros preserves attained **limit** lower
bounds: $o(Y0^z)=o(Y)+z$. Real staircase roots are in $SF$
as truncations of filled canonical singletons, with a possible
last clipped rise or trailing 0, and a root that reached height
$k$ starts with $1,\ldots,k$. It has rank at least
$\tau_{k+1}$ and size at least $k(k+3)/2$.
Each battle is therefore externally finite.

For clarity, here are explicit pacing constants for the Hardy
step. Put $j=\lfloor k/40\rfloor$, $t=j+1$.
Kapila's Theorem 6.14 applied to the canonical $(j)$
supplies strictly descending nonzero $\alpha_i$, for
$0\le i<\ell=2\Psi(j)-t$, starting at
$\alpha_0=\tau_{j+1}$, with ordinary canonical norm at most
$t+i$. For $L=t+i$ use, in order, the **limit** markers
$\omega^2\alpha_i+\omega r$ for $r=100L,100L-1,\ldots,0$.
Multiplication is left ordinal multiplication. Groups are
strictly ordered because $\alpha_i\ge\alpha_{i+1}+1$,
so the older leading term is at least
$\omega^2\alpha_{i+1}+\omega^2$. The original norm of $\omega^2\alpha_i$
is at most $5L$: the exponent change is $e\mapsto 2+e$,
unchanged for infinite $e$ and costing at most four extra
letter-weight units for positive finite $e$; each finite
unit becomes one $\omega^2$ term of cost at most five
including the separator. Smoothing a word of cost $s$ has
cost at most $s^2$, since each entry and its inserted rungs
cost at most its old cost times $s$. The appended $r$
omega terms give the literal NF suffix $(0,1)^r$, needing
no inserted rungs. The smoothed budget bound is
$U(L)=25L^2+300L$.
For sufficiently large $k$, initial size affords $U(t)$
and initial rank exceeds the first marker; the latter is below
$\tau_{j+2}$ since $\omega^2\tau_{j+1}=\tau_{j+1}$
for $j\ge3$. The $100L$ internal transitions of each
group increase true budget by enough to cover
$U(L+1)-U(L)=50L+325$ for $L\ge7$. Each next reserved
marker is strictly below the previously attained limit bound
and feasible; the exact optimum therefore attains it before
skipping it. A marked restart cannot intervene, since an
all-zero word is finite. This proves that the next all-zero
size is at least $\Psi(\lfloor k/40\rfloor)$ eventually,
counting **actual** positive dispatches.

Let $\zeta_i$ be the mature old all-zero sizes, starting
$\zeta_1=1$ after the cold seed. Then
$\zeta_{i+1}\ge\zeta_i+2$ because each new staircase has
size $\zeta_i+2$ and positive cuts only increase size.
When that staircase has height $k$, its size is strictly
below $(k+1)(k+4)/2$, the threshold of the next full rung.
These inequalities make $k$ cofinal and bound **both**
chronological mark indices in the next cluster by a fixed
quadratic in $k$, including the two startup marks. At either
of those next marks at least $\zeta_{i+1}+2$ distinct cells
are visibly 1. From blank, each actual move writes at most one
new 1, so each mark time is at least that number. For any
PA-provably total $f$, taking the finite maximum of $f$
over the fixed polynomial range of mark indices for
$k<40(j+1)$ gives a further PA-provably total function of
$j$. Kapila Corollary 6.22 and the PA-provable-function
classification say $\Psi(j)$ eventually strictly exceeds
that maximum. This proves eventual domination at **both**
marks, not merely a sparse subsequence; a PA proof of
infinitely many marks would give a PA-provably total search
for the $n$-th literal marked transition, a contradiction.

## 4. Reproduction and provenance

The published numbering exchanges rows 0 and 19 of the original
proof-check table and applies the same permutation to every target. The
marked row 11 is unchanged. This is an exact isomorphism of runs,
including tape, head and beep times. See [artifact identity](../../PROVENANCE.md).

```sh
python3 replay.py | cmp - REPLAY.txt
sha256sum -c SHA256SUMS
```

The handwritten checker reads the final numerical table directly,
checks exact tape, head, mark positions/times and strict-high count
on one uninterrupted blank run and separately on smooth prepared
stress cases. Prepared runs are tests of the proved cut law and do
not seed the machine. Earliest actual marks are 11, 15, 55, 59,
187, 191, 1157, 1161. The proof, not that finite prefix, certifies
the subsequent recurrence. The literal reduction uses a delayed
one-tag restoration and the true virgin arm to share restart
authoring; it does not quotient an unchanged 27-row table or
project an external observer.
