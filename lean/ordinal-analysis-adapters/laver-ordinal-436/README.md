# Concrete Laver ordinal capabilities

These are thin adapters to the actual native chart theorems in
[laver-algebras](../../laver-algebras/README.md) and the optional ordinary
ordinal interpretation in [laver-ordinal-mathlib](../../laver-ordinal-mathlib/README.md).

- `rankRecursion`: the ordinal rank of each actual actor is the least upper
  bound of its legal successor ranks plus one.
- `exactRankMap`: the native actor rank agrees pointwise with its intrinsic
  quotient position.
- `chartHistoryIso`: a host-level order isomorphism from two seed classes
  followed by the genuine fair-schedule path order to the compiled quotient.
- `cutExhaustion`: every ordinal below a fixed chart's quotient type occurs
  as a class position. This is distinct from the sparse spectrum of designated
  root ranks across all charts.

There is no computability claim for the choice-based isomorphism. The fixed-chart results and their scope are distinct from the grade-wide calibration below. The independent class-order, descent, embedding, cofinality, and pointwise rank projections are additional actual instances. Cofinality here concerns the history map onto a fixed compiled quotient; it is not a grade-ceiling argument. All named declarations passed strict Lean 4.36.0 with standard axioms only; the rooted accessibility instance is axiom-free.

To share the existing Mathlib cache with the concrete ordinal library, build
that library according to its README, build `../../ordinal-analysis`
using the same Lean 4.36.0 toolchain, and run:
```sh
cd ../../laver-ordinal-mathlib
lake env bash -c 'export LEAN_PATH="$LEAN_PATH:$PWD/../ordinal-analysis/.lake/build/lib/lean"; lean --trust=0 -DwarningAsError=true ../ordinal-analysis-adapters/laver-ordinal-436/LaverConcreteCapabilities.lean'
```
Alternatively the local Lake package declares both dependencies explicitly.

## Finite-order and union calibration

`NativeGradeCalibrationCapabilities.lean` registers the exact supremum, upper-bound and least-upper-bound contracts for both the same-grade selected-query source ranks and the independent native algebraic actor ranks. Each finite profile is indexed by `g` and corresponds to `Z_(g+2)`; the union profiles range over the actual admitted finite-grade roots. The ceiling is the supremum of certified numerical well-order types (and their countable union), not a new arbitrary target valuation. The four `Provides` instances can be synthesized directly and all sixteen theorem/dictionary axiom reports passed strict Lean 4.36.0 using only standard axioms.

## Exact rank selection

`NativeRankSelectorCapabilities.lean` registers exact selector and strict-cut exhaustion dictionaries in the host rank interface. For every actual numerical name, `selectTerm` computes a typed reader term whose normalized quiet root has exactly that name's concrete ordinal position; every ordinal strictly below each finite ceiling and the union ceiling occurs. The master good-name cutoff uses a literal proof in its own grade, not one extra grade. For finite numerical padding, the compiled term asks exactly the finite rank's number of ignored queries. For infinite names a verified unbounded search finds an accepted proof of the precise cutoff sentence **before** compiling it to a reader. The subsequent reader executes that proof's computational content and does not enumerate proofs. The name comparisons use the separate PR ABI adapter in `laver-charts-436`. The selector itself is executable Lean code, not a claimed primitive-recursive proof printer or a realization in an independently fixed external machine model. The host `ExactRankSelector` dictionary supplies the typed rank equality without falsely asserting such an external model.

## Numerical proof selection

`RecursiveCertificateSearch` proves that a single partial recursive machine, in Mathlib's `Nat.Partrec.Code` model, takes an encoded sort and target sequent and returns the least accepted raw proof index. The decoded result is exactly the proof returned by the existing executable certificate search. It uses the actual literal PR checker, with malformed proof codes normalized as in that search. This is the machine implementation of the supplied-goal search phase, not a uniform machine from rank names to goal codes or a machine which serializes an arbitrary selected reader.

`NativeFiniteReaderCode` and `NativeFiniteNameCode` provide literal PR serialization of exact finite-rank readers, for both fixed-grade and master finite names. `PhysicalChartCalibration` establishes the exact physical chart norm at each grade using the verified native-reader spectrum; its proof is distinct from the visible-chart direct upper argument.

`ConcreteSearchMachine.actualSearchCode` is the explicit executable machine code implementing the supplied-goal search, obtained using the generic literal PR compiler from `ArithmeticCodingMathlib.LiteralRecursiveMachine`. The proof gives exact evaluation and returned proof, not just a machine existence theorem. `PhysicalChartCapabilities` supplies neutral grade and union calibration, upper and least dictionaries for the actual physical chart family.

`UniformGoalSearch` gives a total recursive least proof-index selector for any primitively recursively serialized family of literal comparator ASTs equipped with checked well-order certificates. `FormulaMachineExact` proves exact representation formula encoding by the compiled machine; `GoalEnvelope` wraps its result in the precise source target sequent. These generic theorems do not by themselves establish computability of the particular fixed-grade or master name-to-comparator serializer or literal infinite-reader serialization. `ClockSyntaxPR` and `WideSyntaxPR` verify the numerical serialization of the actual fixed and all-width clock programs.

`WidthGoalSearch` specializes the uniform theorem to the deployed cofinal family: a total recursive proof-index selector from every numerical grade and width, and from every all-width grade. The exact returned decoded proofs equal the existing source-level search outputs, and the independent Mathlib machine-code existence theorem gives the numerical machine ABI. It does not serialize the infinite-rank reader term itself.

`ActualCutSyntax` closes the exact literal PR serialization of the fixed-grade and same-grade master cut comparators. `ExactNameGoalSearch` gives actual total recursive least-certificate index machines from arbitrary ordinal names, with exact agreement with the existing native source proof selector. `ExactReaderPackage` computes the complete numerical compiler input (sort, serialized comparator AST, accepted raw proof index); the intrinsic `NativeReaderPackage.compilePackage` executable parser/checker/compiler returns the literal historical reader term code. The exact output theorem covers both fixed and master name families. A separate Mathlib machine realization of the entire dependent proof-to-term compiler is not asserted.
