# PA(P): a proof-producing family cofinal in ε₀

This isolated supplement reads pinned public files without changing them.
It is about the **finite PA(P) rules** below, not the second-order stock
checker. No set theory or Henkin argument is needed for the lower bound.

Write τ₀ = 0 and τₙ₊₁ = ω^τₙ. For every natural n the same construction gives:

1. A literal arithmetic formula `formula n` and finite Hilbert proof data
   `build n : Cert (TI (formula n))`.
2. A 0/1 primitive-recursive comparison `compiler n`, and an independently
   runnable scanner `fast n`. At **all** standard inputs they compute exactly
   that formula, with slot 0 the earlier and slot 1 the later element.
3. A bijection from all naturals, in this comparison, onto **all** canonical
   CNFs below τₙ₊₂. In particular n=0 gives ω, n=1 gives ω^ω, and n=2 gives
   ω^(ω^ω). Every CNF in the pinned E0 notation occurs at some finite stage.

Conversely, given a finite proof p of a TI formula and a strict linear
comparison agreeing with its arithmetic edge, the code chooses stage
`index p = allowance p + 3` **from the proof**. The original comparison
embeds there, and the stage does not map strictly back. Thus the two
families have the same upper bounds. This is a supremum result, not a
canonical notation assignment to individual proofs.

## Exact interface

Namespace `PALogic.Spec.PA.Unary.Fib` and subnamespace `Powers`.
The public [rules](https://github.com/Mira-Cult/math/blob/8d3b2795dc0e51496110c276613fba42e9cfb1ff/notes/logic/arithmetic-clock-calibration/pa-proof-budget/PAStage.lean)
extend the arithmetic language by one fresh **predicate letter** P and
allow its use in induction. The edge e is arithmetic, without P. In this
language the actual goal is

```text
TI(e) := (∀x. ((∀y. e(y,x) → P(y)) → P(x))) → ∀x. P(x).
```

The [finite certificate](https://github.com/Mira-Cult/math/blob/8d3b2795dc0e51496110c276613fba42e9cfb1ff/notes/logic/arithmetic-clock-calibration/pa-proof-budget/PACert.lean)
retains the Hilbert proof as data. Its existence is equivalent to the
corresponding derivability judgment. There is no set quantifier binding P.
The outer n indexes a family of proofs in Lean; this is **not** one
object-language theorem quantifying over n.

| Independently checkable claim | Files and declarations |
|---|---|
| A concrete source example at ω^ω using literal `<` on the old axis | [PAGuard](PAGuard.lean) `Code.positive`, `Code.omegaTruth`; [PAWeight](PAWeight.lean) `Chart.exactOmega` |
| Uniform proof-producing step and iteration | [PACompose](PACompose.lean) `Remap.Record.next`; [PAPowers](PAPowers.lean) `build`, `proved`, `names` |
| Standard arithmetic edge and PR bit | [PAPowers](PAPowers.lean) `linear`, `binary`, `measures`; [PAExecutable](PAExecutable.lean) `compiled`, `executed`, `reads` |
| Onto every open tower cut, and cofinality | [PAWeight](PAWeight.lean) `Chart.power`; [PAPowers](PAPowers.lean) `exactRank`, `covers`, `cofinal` |
| Strict interleaving, same upper bounds | [PACompare](PACompare.lean) `span`, `actual`, `member`, `sameBounds` |

The short natural-axis example and stage 1 of the iterative version have
the **same** comparator and order type, not identical formulas: the latter
uses the general old-proof adapter even for the first step.

## How the finite proof works

**Coding.** The [vector code](PAVector.lean) uses the existing pairing
`encode(i,j) = tri(i+j)+j`. Code 0 is the zero vector. Repeatedly unpair,
taking the first component as the next coefficient and continuing with
the second. Nonzero tails strictly decrease. `Coeff.finite`, `covers`
and `unique` show that this is a bijection with finite-support vectors,
not a code with malformed elements or nonunique trailing zeros.

Given a strict linear index order A on the naturals, write C(a,z,x) for
agreement of z and x at every index above a. Let R(a,x,d) say x has
coefficient d at a. Let B(w,x) mean that at some index i, w has a
smaller coefficient than x and they agree strictly above i. In the
standard naturals this is the highest-disagreement comparison. The
candidate i is numerically below x, and disagreement searches can stop
at w+x. These are ordinary numerical bounds, **not** bounds in A.

**The exact arithmetic formula matters.** The new edge is

```text
e′(w,x) := Good(x) ∧ B(w,x).
```

[The local chart](PACell.lean) spells out Good(x), using only arithmetic
and the old arithmetic edge for A. It demands a cone through x closed
under B-predecessors, a digit at each index, and this rule for each cone
C(a,z,–) containing x, with d the digit of x at a:

* Either all in-cone predecessors of x have a smaller a-digit;
* or there is b below a such that C(b,x,–) contains x, lies inside the
  parent, and each in-parent predecessor of **any** member of this child
  remains in the child or has a smaller a-digit.

In standard arithmetic these tests hold for every x: use the greatest
support index (any index for empty support) at the top, then the greatest
support index strictly below a when one exists. If no such index exists,
a smaller nonnegative coefficient strictly below a is impossible.
See [`Code.good`](PAGuard.lean). This uses linearity, not a prior assumption
that A is well-founded. [PAProgram](PAProgram.lean), [PABoxes](PABoxes.lean)
and [PAPlaneChart](PAPlaneChart.lean) connect the actual bounded PR scans
and standard arithmetic formulas.

**Within the Hilbert proof** there is no appeal to this standard truth
calculation. Assuming progress for e′, any x failing Good is already
settled: it has no incoming e′ edges. At a passing x the chart supplies
the required data. Define M(a) to say that on every cone at a, if P is
progressive for B restricted to the cone then every member satisfies P.
Assume M(b) for b below a, fix a cone and use ordinary strong induction
on its a-digit. A smaller digit is covered by that induction. In the
child case the local rule proves progress on the entire child, so M(b)
applies and includes x. This proves the step for M. Old-axis TI with
predicate M gives every M(a); the top cone finishes the proof.
[PAInfer](PAInfer.lean), [PAStrong](PAStrong.lean) and [PAStep](PAStep.lean)
elaborate these deductions into the original finite rules.

**Reusing the old proof.** An external comparison of truth values would
not permit replacing the old TI formula inside a derivation. Instead
[PARemap](PARemap.lean) and [PAPlug](PAPlug.lean) shift every old proof
variable by k and replace each predicate occurrence by an instance of M,
including inside induction and equality substitution. Choose k larger than
66 and every name of M in its two receiving presentations. This choice
does not depend on the new axis formula: M reads only the cone and
comparison predicates and P. The old edge itself is carried to slots
64 and 65; its internal binders are at least k+2. [PAWires](PAWires.lean),
[PATunnel](PATunnel.lean) and [PACarrier](PACarrier.lean) transfer those
two slots by equality to 21 and k+1, eliminate the extra port slot, and
return the exact instance expected by `climb`. No derivation of guard
elimination or internal equivalence to an unguarded PR graph is claimed.

**Rank and upper comparison.** [PAWeight](PAWeight.lean) converts
coefficient vectors to canonical CNFs by natural sum of the corresponding
monomials. Multiplicities give injectivity, highest disagreement gives
order reflection, and finite support of each CNF gives surjectivity.
For the converse, the pinned `boundedOf` sends every directed edge to a
strict decrease below τ_(allowance p+4). The chosen stage goes one tower
higher, so it also contains the endpoint forbidden by `excludes`.
`Powers.Source` ranges over strict linear binary PR comparisons on **all**
naturals with an arithmetic presentation having only slots 0 and 1 free,
standard agreement and a PA(P) proof of that presentation's TI.
`sameBounds` compares upper bounds via strict edge-preserving maps;
`actual` proves injectivity and reflection when linearity is supplied.
These embedding witnesses are existential, not asserted computable.

## Replay

Use Python 3 and Lean 4.36.0. Point `--math` at a checkout of
[Mira-Cult/math at 8d3b2795dc](https://github.com/Mira-Cult/math/tree/8d3b2795dc0e51496110c276613fba42e9cfb1ff)
containing the 17 public files listed in [sources.sha256](sources.sha256).
Only those bytes are read; the checker never fetches, resets or builds
in either checkout. From this directory:

```sh
python3 check.py --math /path/to/math --plan
LEAN=/path/to/lean-4.36.0/bin/lean python3 check.py --math /path/to/math
```

The replay builds 39 modules in a fresh temporary directory with one
thread, `--trust=0` and warnings as errors. Only the deprecation linter on
the unchanged public Ordinal and PATrace files is suppressed. It compares
the final [36 reports](audit.txt) byte-for-byte. The largest reported
axiom set is propext, Classical.choice and Quot.sound. This is an isolated
Lean replay, not the upstream project's test suite.

[The direct scanner](PAExecutable.lean) prints `(true, false, true, false)`.
In particular 2 and 3 switch order between stages 0 and 1: as vectors
3 denotes 2 and 2 denotes ω. The singleton supports at those indices
(codes 5 and 20) switch in turn. `reversals` checks the positive
directions by kernel reduction. This exercises the comparison without
expanding a proof. The proof producer is typechecked uniformly, not
benchmarked as a practical proof serializer; normalizing the expanded
arithmetic graphs or proof trees can be very expensive.
