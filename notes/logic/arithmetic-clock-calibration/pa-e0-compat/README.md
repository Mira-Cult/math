# Cantor cuts and Goodstein on the PA arrow clock

**Optional, downstream of [the PA floor](../pa-arrow-floor/).** Nothing
in the floor imports this directory, downloads a dependency or needs the
public arithmetic library. The optional adapter imports the unchanged machine and its closure theorem.

For each $m\ge0$, the whole **closed** interval
$[0,\tau_{m+2}]$ of the existing hereditary Cantor notation embeds
into the legal extension-first KB histories of guard $d=m+4$.
Here $\tau_0=0$ and $\tau_{i+1}=\omega^{\tau_i}$.
This holds separately for the full physical tree and the established
prompt projection. It is an order embedding, not just an ordinal height
inequality. There is also a standalone Goodstein client.

## Replay without changing the core

Use Python 3.9+, Lean **4.36.0** and the exact public
[`BeeperPA/Ordinal.lean`](https://github.com/Mira-Cult/math/blob/f4a4150a2440c695573befb004601a8e47582c96/turing-machines/pa-independent-beepers/lean/BeeperPA/Ordinal.lean)
at `f4a4150a2440c695573befb004601a8e47582c96`
(SHA-256 `06d118c1d4e99f433ae289288d629c6988844b70412c3910ff7fd67c9b9b2c5d`).
The [in-tree file](../../../../turing-machines/pa-independent-beepers/lean/BeeperPA/Ordinal.lean)
already has these exact bytes. The checker uses it in place, verifies
the SHA-256, and never fetches a dependency. All commands below start
in this directory, with the indicated toolchain on PATH. If needed set
`LEAN` to the absolute path of the Lean 4.36.0 executable.

```sh
lake build plan                       # source hashes and import order
lake build goodstein                  # two Lean files; no clock imports
lake build clock                      # optional clock adapter
lake build both                       # includes the paidRun comparison
```

The last two commands are alternatives. This directory is its own Lake
package, not a dependency of the parent. Plain `lake build` has no default
target (4.36 prints an empty-build warning). The named targets run the
same checker as the standalone commands:

```sh
python3 check.py goodstein              # 2 inputs
python3 check.py clock                  # 62 inputs
python3 check.py both --plan            # 64 inputs, no Lean
python3 check.py both                   # 64 inputs, full replay
```

Clock replay compiles the machine, rank and KB dependency closure; the
standalone Goodstein target does not. Each replay uses a fresh temporary
directory and no project `.olean` files from prior builds.
If using an exported subtree rather than this repository, the standalone
script accepts a local path to the same pinned file after the target name;
the byte check is identical.

The pinned public file is staged byte-for-byte as `Ordinal.lean` and
imported as `Ordinal`; its Lean namespace remains `BeeperPA.Ordinal`.
Only for that upstream source, `-Dlinter.deprecated=false` accepts its
three old tactic aliases (`if_pos`, `if_neg`, `dif_neg`).
All sources run with `-j1 --trust=0 -DwarningAsError=true`. The new probes
check the standard axiom list (propext, Classical.choice, Quot.sound).
No Mathlib, ONote, PALogic or separate Goodstein package is needed.

[imports.sha256](imports.sha256) lists, in dependency order, the 57
[core sources](../core/src/) and two [floor inputs](../pa-arrow-floor/).
The core contributes the literal machine, the computation tree,
the word packing and the extension-first KB order. The floor supplies
the actual transition restriction and safety proof. This comparison
uses no PA source-proof compiler.

## Checked statements

* [ArrowLiteral.lean](ArrowLiteral.lean): `Aperture.Arrow.Pure.lower`
  realizes a typed ladder in the restricted machine. A ground value can
  hold an unobserved gate. The gate does not ask until Observe. The
  guide uses the ordinary lexical pool, guards, continuations and
  numeral loop. `Walk` disallows Ask inside evaluation; these spans can
  still contain Build and Launch, which count in the prompt projection.
* [Anchor.lean](Anchor.lean): `Pure.Anchor.concrete` supplies a function
  on public E0 terms whose values on the named interval are **valid**
  packed histories, preserving *and reflecting* strict order.
  `concreteBelow` specializes to any given ceiling $a$ using
  guard $4+\operatorname{height}(a)$, where height follows only
  leading exponents (height of zero is zero).
* [Canonical.lean](Canonical.lean): `Canonical.same` reads hereditary
  notation back at its own base. `ordered`, `normal` and `invariant`
  prove strict order, canonicality and preservation of the notation
  on hereditary base change $2\le b\le c$.
  `lower` pays for **subtraction by one** when the old number is positive.
  `standard` and `stops` specialize the run to successive bases 2, 3, 4, …
  and prove termination in Lean using the public `E0.wf_lt`.
* [GoodsteinClock.lean](GoodsteinClock.lean): `Pure.Anchor.paidRun`
  gives each step of this standard run a valid label at the **same**
  guard fixed by the starting number. Each positive step is a strict KB
  decrease. These are independently valid histories, not necessarily
  extensions of one another or one actual play.

For instance `worked` checks
$$
  4=2^{2^1}\quad\longmapsto\quad 3^{3^1}=27
  \quad\longmapsto\quad 26=3^2\cdot2+3\cdot2+2.
$$
The first arrow leaves the ordinal $\omega^\omega$ unchanged.
The second lowers it to $\omega^2\cdot2+\omega\cdot2+2$.

## Why the lower comparison is ordered

At ground type `Rich(t,a)` requires each smaller canonical target to
be realizable on arbitrarily late children (a leaf covers only zero).
At one higher arrow level, a carrier of parameter $e$ sends any
input of parameter $b$ to one of parameter $b+\omega^e$.
A one-prompt tick and every iterated choice operator carry zero in
their own type. For a choice over iteration counts, `blockMany` is
the elementary cofinality calculation: repeating the addition of
$\omega^e$ to $b$ reaches past every proper cut of
$b+\omega^{e+1}$. `upRaises` transports that statement one level
through a fixed left prefix. These are comparisons on the original
`RawE0` constructors, not assumptions about abstract ordinal ranks.

To allocate ordered branches, at position $n$ cover all smaller
proposals coded at most $n$ by one bound strictly below the present
target. Each source point is assigned to the **first** bound covering
it. That first index is monotone, even though no monotonicity of the
chosen bounds is assumed. `selectLate` makes actual Ask indices strictly
increasing. A tie recurses inside the same child; the local maximum maps
to the local empty word. `propagate` grafts a common physical prefix
before the split. Thus the first distinguishing digit is in order,
and proper extension precedes its prefix as required.

The map is existential (classical choice), not an executable or
primitive-recursive selector. It does not identify public
`E0.fund a n` with the child carrying the same digit: at $\omega$
the public indexing starts at 1, whereas the first ladder permits
zero iterations. These are lower comparisons, not a per-guard
equality of ranks, a formal PA proof compiler, or a proof in PA of
uniform Goodstein termination. The separate PA(P) calibration and
its limits remain in [CALIBRATION.md](../pa-arrow-floor/CALIBRATION.md).

## Scope of verification

The adapter modules were checked separately with their pinned parent
objects before packaging; the public core replaces two cited-source
comments in `Z3Source.lean` without changing any declaration. The
manifest pins those public bytes. The nine new probes printed only the three standard axioms.
The standalone `goodstein` target has a separate two-file cold replay;
that check does not compile the clock. The 64-input plan tests the input
pins and import order, not the proofs. Use `lake build both` to replay
the entire comparison from source.
