import ExactNameGoalSearch
import NativeReaderPackage

/-! Exact same-grade numeric packages. The package is recursively computed, and its executable consumer emits the literal native reader. This does not claim a Mathlib machine realization of the entire term compiler. -/
namespace NativeQuery.ExactReaderPackage
open Aperture Aperture.Bridge Aperture.Graded.PrimitiveDescent.Index
open NativeQuery.ExactNameGoalSearch NativeQuery.SerialCutSyntax
open NativeCertificateSearch NativeQuery.NativeChronologicalOracle
open NativeLongAsk.FinitePlan.Numeric.HistoricalCodec Z3Source
noncomputable section

def fixedPackage (a : Nat × Nat) : Package := (fixedK a,fixedCutCode a.1 a.2,fixedIndex a)
def masterPackage (a : Nat) : Package := (masterK a,masterCutCode a,masterIndex a)

theorem fixedPackageComputable : Computable fixedPackage :=
  Computable.pair ((Primrec.nat_add.comp Primrec.fst (Primrec.const 2)).to_comp)
    (Computable.pair fixedCutCodePR.to_comp fixedIndexComputable)

theorem masterPackageComputable : Computable masterPackage :=
  Computable.pair ((Primrec.nat_add.comp Aperture.ComputabilityBridge.firstPrim (Primrec.const 2)).to_comp)
    (Computable.pair masterCutCodePR.to_comp masterIndexComputable)

theorem fixedPackageExact (a : Nat × Nat) :
    compilePackage (fixedPackage a)=some (tCode (GradeRankSelector.selectInfinite a.1 a.2).term) := by
  have hp : Accepts (fixedK a) (fixedP a) (fixedIndex a) := by
    unfold Accepts
    rw [←fixedIndexExact a]
    exact (GradeRankSelector.selectProof a.1 a.2).checked
  unfold fixedPackage
  rw [fixedCutCodeExact]
  change compilePackage (fixedK a,serial (fixedP a),fixedIndex a)=_
  rw [compilePackageExact hp]
  have e : (⟨fixedP a,decodedProof (fixedIndex a),hp⟩ : Aperture.Tier.Source.Target.Input (fixedK a)) =
      GradeRankSelector.selectProof a.1 a.2 := by
    cases a with
    | mk g a =>
      cases hh : GradeRankSelector.selectProof g a with
      | mk p f h =>
        have ep : p=GradeRankSelector.nameCutCode g a := by
          have := GradeRankSelector.selectProofCode g a
          rw [hh] at this
          exact this
        have ef : f=decodedProof (fixedIndex (g,a)) := by
          have := fixedIndexExact (g,a)
          rw [hh] at this
          exact this
        subst p; subst f
        rfl
  rw [e]
  rfl

theorem masterPackageExact (a : Nat) :
    compilePackage (masterPackage a)=some (tCode (LocalMasterSelector.selectInfinite a).term) := by
  have hp : Accepts (masterK a) (masterP a) (masterIndex a) := by
    unfold Accepts
    rw [←masterIndexExact a]
    exact (LocalMasterSelector.selectProof a).checked
  unfold masterPackage
  rw [masterCutCodeExact]
  change compilePackage (masterK a,serial (masterP a),masterIndex a)=_
  rw [compilePackageExact hp]
  have e : (⟨masterP a,decodedProof (masterIndex a),hp⟩ : Aperture.Tier.Source.Target.Input (masterK a)) =
      LocalMasterSelector.selectProof a := by
    cases hh : LocalMasterSelector.selectProof a with
    | mk p f h =>
      have ep : p=LocalMasterSelector.cutCode a := by
        have := LocalMasterSelector.selectProofCode a
        rw [hh] at this
        exact this
      have ef : f=decodedProof (masterIndex a) := by
        have := masterIndexExact a
        rw [hh] at this
        exact this
      subst p; subst f
      rfl
  rw [e]
  rfl

#print axioms fixedPackageComputable
#print axioms masterPackageComputable
#print axioms fixedPackageExact
#print axioms masterPackageExact
end
end NativeQuery.ExactReaderPackage
