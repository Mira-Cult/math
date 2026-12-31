import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FullObjectWO
import NativeExactReaderRank
set_option autoImplicit false
namespace ClassicalBuchholz.FullObject
open Aperture.Bridge Aperture.Code
open Z3Source
open ClassicalBuchholz.FullNumeric
open Aperture.Levels
open NativeLongAsk.HistoricalQuietGraph NativeConcreteOrdinal NativeCalibration
noncomputable section

theorem paddedBit (a b : Nat) : test paddedCompare a b=0 ∨ test paddedCompare a b=1 := by
  have h : test paddedCompare a b =
      if unary countableValidPR a=1 then
        (if unary countableValidPR b=1 then test comparePR a b else 0)
      else if unary countableValidPR b=1 then 1 else if a<b then 1 else 0 := by
    unfold test paddedCompare
    simp only [runEq,runOne,runInc,runLt]
    rfl
  rw [h]
  split
  · split
    · rw [comparePRExact]
      cases beforeCode a b <;> simp
    · exact Or.inl rfl
  · split
    · exact Or.inr rfl
    · split <;> simp

noncomputable def exactPresent : Present 2 where
  toInput := ⟨paddedCompare,Classical.choose omegaIndexStock,Classical.choose_spec omegaIndexStock⟩
  binary := paddedBit
  irreflexive a h := (lt_irrefl (paddedRank a)) ((paddedRankExact a a).mp ((paddedRawExact a a).mp h))
  transitive h g := (paddedRawExact _ _).mpr ((paddedRankExact _ _).mpr
    (lt_trans ((paddedRankExact _ _).mp ((paddedRawExact _ _).mp h))
      ((paddedRankExact _ _).mp ((paddedRawExact _ _).mp g))))
  linear a b := by
    rcases lt_trichotomy (paddedRank a) (paddedRank b) with h|h|h
    · exact Or.inr (Or.inl ((paddedRawExact _ _).mpr ((paddedRankExact _ _).mpr h)))
    · exact Or.inl (paddedRankInjective h)
    · exact Or.inr (Or.inr ((paddedRawExact _ _).mpr ((paddedRankExact _ _).mpr h)))

theorem exactPresentType : Ordinal.type (presentRelation exactPresent)=Full.fullBenchmark := by
  rw [←paddedType]
  apply Ordinal.type_eq.mpr
  exact ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := fun {a b} => (paddedRawExact a b).symm }⟩

theorem fullBenchmark_lt_Z2 : Full.fullBenchmark < gradeNorm 2 := by
  obtain ⟨q,hq,he⟩ := exactProofReaderWitness exactPresent
  rw [exactPresentType] at he
  rw [←he]
  exact lt_of_le_of_lt (sourceLeRoot source q) (gradeRootNormStrict (by decide) q hq)

#print axioms exactPresent
#print axioms exactPresentType
#print axioms fullBenchmark_lt_Z2
end
end ClassicalBuchholz.FullObject
