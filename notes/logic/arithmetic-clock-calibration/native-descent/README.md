# Native primitive-recursive descent for finite-order arithmetic

**[Download the complete Lean sources](native-pra-descent-lean-4.36.0.tar.gz)** · [Return to the graph-clock calibration](../README.md)

The linked theorem files are mirrored for browsing. The entry file has added scope comments; its declarations and proof bodies are unchanged. Build from the frozen archive, which contains the exact audited source dependency closure.

This standalone Lean source package accompanies Graph Clocks for Finite-Order
Arithmetic. It includes the checked primitive-recursive reduction from a
contradiction proof in choice-free finite-order arithmetic to strict descent
in an exact native history order.

## Reader’s guide

Start at [ApertureUmbrella.lean](src/ApertureUmbrella.lean). **Aperture.Umbrella.rawZ2**,
**Aperture.Umbrella.rawFinite**, and **Aperture.Umbrella.rawUnion** give
derivations in object-language PRA (primitive recursive arithmetic), with
no extra axiom or hypothesis. The formula proved by PRA has the contradiction
proof test as its antecedent. Informally, for the fixed primitive-recursive
program F and every proof number p and stage n, if p checks as a derivation
of the literal sequent with empty antecedent and succedent 0 = S 0, then
F(n+1,p) is strictly earlier than F(n,p). The binary program takes stage
first and proof second. Grade g corresponds to g+2 sorts. The union theorem
computes the finite source grade once from p; there is no object sort
quantifying over grades.

- [NativeComplete.lean](src/NativeComplete.lean) also exposes the empty-sequent
  variants.
- [OmegaHotelEmbed.lean](src/OmegaHotelEmbed.lean) gives the same reduction with
  legal histories only, and strict comparison of stages exactly in reverse
  numerical order on accepted inputs.
- [OmegaAdmittedRank.lean](src/OmegaAdmittedRank.lean) gives the external order
  types for the legal-history comparators. Well-foundedness is **not** proved
  inside PRA. No external well-order hypothesis is used for the object-language
  descent argument.
- [StockTheory.lean](src/StockTheory.lean) and [StockSetPath.lean](src/StockSetPath.lean)
  cover the stock induction/comprehension presentation and an alternate
  presentation with a set-induction hypothesis.

This package does not include the separate metered relative Gentzen reducer,
the optional Foundation adapter, or the alternate-kernel export runs. It does
not claim a primitive-recursive printer of the whole object-PRA proof tree,
unrestricted stock cut elimination, or a calibration of every subsystem.

### How to read the Lean conclusion

`Derives plain []` is derivability in the coded object theory PRA with empty extra assumptions. `Q.fixedFor`, `Q.accepts`, and `Q.omegaFor` are antecedent proof-code tests in the respective statements, not Lean-side assumptions of consistency or well-foundedness. The theorem does not invoke the separate relative Gentzen reducer. See the [calibration FAQ at the revised paper](https://github.com/Mira-Cult/math/pull/72).

## Replay without a private checkout

Verify and extract the download in a fresh directory, then replay:

```sh
printf '%s  %s\n' 'ed4a353a368083174cfb7c70c1fd7bd66d8533aadff7e105a4c20682450c5a62' 'native-pra-descent-lean-4.36.0.tar.gz' | sha256sum -c -
tar -xzf 'native-pra-descent-lean-4.36.0.tar.gz'
cd 'native-pra-release'
```

```sh
python3 -B check.py --verify-only
python3 -B check.py --lean /path/to/lean-4.36.0/bin/lean -j 4
```

The first command verifies exact source bytes only. The second builds into a
fresh temporary directory with kernel trust zero and warnings treated as
errors, checking all reported axioms against Lean's standard three. It needs
the official Lean 4.36.0 toolchain and Python 3.9 or newer, but no private
checkout, precompiled project artifacts, or dependency download. Output is
sent to stdout; redirect it to retain an axiom transcript.

The source manifest contains 1,027 distinct modules and has SHA-256
`743bebe34cb0b82c51fa4b08e171d52eef2dc7f1898229c8160eddb6268e82ae`.
An earlier cold replay of these exact Lean inputs reported 1,303 axiom probes;
this is an expected count, not a count of distinct mathematical theorems.

## Provenance

This package is by Mira, with OpenAI and Gemini research and formalization
assistance. The underlying public graph-clock calibration is in the
[Mira-Cult/math repository](https://github.com/Mira-Cult/math/tree/4e876b78190cedcc96378c66e21922b43d72aff0/notes/logic/arithmetic-clock-calibration).
The standalone package retains the exact Lean bytes of the audited native
closure and bundles its public dependencies to avoid version drift.
