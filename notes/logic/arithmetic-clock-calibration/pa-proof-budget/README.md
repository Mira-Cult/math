# From one PA(P) induction proof to a finite clock guard

This optional package takes a **finite Hilbert proof** of transfinite
induction for a comparison formula in one fresh predicate. It computes
a sufficient guard for [the PA arrow clock](../pa-arrow-floor/) before
any answers arrive. At that guard Lean proves the existence of valid
clock labels that decrease on each answer, up to and including the
first failed edge.

The input convention is important. This is PA with induction allowed
in the language of a fresh unary predicate P, not quantification over
all sets inside first-order PA. One proof of TI in that language is
required. A list of separate proofs for individual formulas is not the
input. [PAStage.lean](PAStage.lean) proves conservativity on formulas
in the original language. See [PA-BUDGET.md](PA-BUDGET.md) for the
proof details, including the cut reduction and the Cantor bound.

## The checked guard and the two maps

Use the namespace `PALogic.Spec.PA.Unary`. For `p : Cert (TI e)`
the computation is

```text
guardOf p = allowance p + 6
          = weight p + cost (TI e) + cost (lift e) + 13.
```

[The finite scan](PACert.lean) depends only on the syntax and the proof
certificate. It is a sufficient guard, not a claimed minimum. It is
not a bound on execution time or on the number of future answers.
`certificate` relates *existence* of a certificate to the proof relation.
The computable scan takes the data in `Cert`, not a proof erased into Prop.

Write `E y x = true` when y precedes x. For the chosen assignment ρ,
`Directed E e ρ` requires **only** that each such edge makes e true
at ρ updated with x in slot 1 and y in slot 0. No proof of the converse,
of linearity, or of well-foundedness is an input to the forward comparison.

[PAClockCert.lean](PAClockCert.lean) supplies the client:

* `clocksOf` gives position and answer labels at `guardOf p`.
  Positions strictly decrease on every E-edge. A response label
  strictly decreases when any digit is appended to a prefix whose
  consecutive pairs are E-edges, including when the new edge fails.
  Already failed prefixes share one label.
* `embeddingOf` assumes trichotomy and proves the position map is
  injective, preserves strict order and reflects it.
* `noAllBlocks` rules out one such TI proof when the comparison
  receives a strict-order-preserving map from the **valid** words
  of each guard in one mode. These maps need not be coherent. In
  particular this applies to the rootless sum by guard, whenever
  the arithmetical presentation covers those edges: include a word
  in its own guard summand. This last instantiation is an explanation,
  not a checked arithmetization of that particular sum.

Both maps land in packed **valid histories**, never invalid-word codes.
They work separately for the physical tree (`full = true`) and the
prompt tree (`false`, retaining Launch, Build and Ask). These KB labels
are not necessarily nested: this does **not** identify an answer
sequence with a single play of the board. Only the guard computation
is explicit; the maps use classical minimizers, not an executable
procedure for finding labels.

[PAClock.lean](PAClock.lean) gives the corresponding existence results
`onClock`, `intoClock` and `onAnswers` directly for a derivation in Prop,
without asking the caller to present the certificate. The arithmetic is
the same: the proof gives labels below τ(n+4), where τ(0)=0 and
τ(i+1)=ω^τ(i). Apply [Anchor.concrete](../pa-e0-compat/Anchor.lean)
at m=n+2 to place this interval at guard m+4=n+6.

These proofs do not formalize the converse arithmetic TI proofs for
each fixed block or all the claims in [the floor's paper calibration](../pa-arrow-floor/CALIBRATION.md).
In particular the existential label maps here are distinct from that
paper's effective guide.

## Independent replay

Use Python 3.9+ and Lean **4.36.0**. This is an independent Lake package
without a default target. Nothing in the main clock or the PA floor
imports it. From this directory, run one of:

```sh
lake build plan        # 71 inputs: local paths, dependency pins, import order
lake build source      # 8 files: the two public sources and six proof modules
lake build clock       # 71 files: source plus clock comparison
```

The standalone equivalents are `python3 check.py clock --plan`,
`python3 check.py source` and `python3 check.py clock`. The clock run
includes the source run. Use `LEAN=/absolute/path/to/lean` if needed.
`--plan` never invokes Lean. Every proof replay assembles source into
a fresh temporary directory and uses `-j1 --trust=0 -DwarningAsError=true`.
The [checker](check.py) verifies ten source axiom probes and, on the
clock route, another seven client probes. No precompiled project objects
or external package download is needed.

Two files already in this repository supply the exact public inputs.
Their bytes are checked against revision
`f4a4150a2440c695573befb004601a8e47582c96`:

* [PALogic/Spec.lean](../../../../lean/pa-logic/PALogic/Spec.lean),
  SHA-256 `b2eb018e06062fe8a21b4b18d50c909fbb4db0dce7996406df21a55337515460`.
* [BeeperPA/Ordinal.lean](../../../../turing-machines/pa-independent-beepers/lean/BeeperPA/Ordinal.lean),
  SHA-256 `06d118c1d4e99f433ae289288d629c6988844b70412c3910ff7fd67c9b9b2c5d`.

The script stages them unchanged as `PALogic.Spec` and `Ordinal`.
It does not build either surrounding project. The new package compiles
both sources with the same Lean version; only `Ordinal` gets the
flag `-Dlinter.deprecated=false` for its three old tactic aliases.
For a partial checkout, `--repo PATH` can point to a different local
tree containing the same two pinned files. The optional clock route
also checks [61 input digests](clock.sha256) from the sibling core,
floor and Cantor comparison. There is no Mathlib dependency.

## Verification boundary

The eight local Lean modules were checked separately at trust zero
against their compiled imports. This included both concrete clients and
the axiom probes. The local input plan checks dependency pins and order,
not the proofs. A complete cold run of the 71-file clock package is a
separate check; the standalone command above performs it.
