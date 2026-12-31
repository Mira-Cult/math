import NativeHistoricalRuntimeTransfer

namespace NativeLongAsk.HistoricalQuietGraph
open NativeCalibration NativeConcreteOrdinal NativeLazyReceipt.Semantic
open NativeQuery.NativeChronologicalRuntime NativeQuery.NativeCPSRuntime
open NativeQuery.NativeChronologicalOracle Aperture.Levels
open Ordinal
noncomputable section

/-- Source-level version of the descending-reader coverage bound.
In particular the lower bound does not need the algebraic exponent
amplification. -/
theorem sourceCoverageBound {S : Type} (G : SourceGraph S) (r : Nat→Nat→Prop)
    [IsWellOrder Nat r] (C : DescendingCoverage G r) (q : S) (hq : C.holds q none) :
    Ordinal.type r ≤ sourceOrdinalRank G q := by
  by_contra! bad
  obtain ⟨x,hx⟩ := Ordinal.typein_surj r bad
  obtain ⟨p,e,hp⟩ := C.start q x hq
  have a := coversPosition G r C x p hp
  rw [hx] at a
  exact (not_lt_of_ge a) (lt_of_lt_of_le (lt_add_one _) (edgeRankSuccLe G e))

theorem sourceGradeCalibrationOfCompiler {k : Nat} (hk : 2≤k)
    (compile : ∀ i : Present k, ∃ q : State, GradeRoot k q ∧
      TerminalFailure actualObserver (presentRelation i) q) :
    (⨆ q : {q : State // GradeRoot k q}, sourceOrdinalRank source q.val) = gradeNorm k := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro q
    exact le_trans (sourceLeRoot source q.val) (le_of_lt (gradeRootNormStrict hk q.val q.property))
  · unfold gradeNorm
    apply Ordinal.iSup_le
    intro i
    obtain ⟨q,hq,hC⟩ := compile i
    let C := coverageOfTerminalFailure actualObserver (presentRelation i) q hC
    have hl := sourceCoverageBound source (presentRelation i) C q ⟨[],ObservedTrace.root⟩
    exact le_trans hl (Ordinal.le_iSup (fun x : {q : State // GradeRoot k q} =>
      sourceOrdinalRank source x.val) ⟨q,hq⟩)

#print axioms sourceCoverageBound
#print axioms sourceGradeCalibrationOfCompiler

theorem sourceAllGradesCalibrationOfCompiler
    (compile : ∀ k, 2≤k → ∀ i : Present k, ∃ q : State, GradeRoot k q ∧
      TerminalFailure actualObserver (presentRelation i) q) :
    (⨆ q : {q : State // ∃ g : Nat, GradeRoot (g+2) q}, sourceOrdinalRank source q.val) =
      ⨆ g : Nat, gradeNorm (g+2) := by
  have h (g : Nat) := sourceGradeCalibrationOfCompiler (k:=g+2) (by omega) (compile (g+2) (by omega))
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro q
    obtain ⟨g,hg⟩ := q.property
    have e := Ordinal.le_iSup (fun x : {x : State // GradeRoot (g+2) x} =>
      sourceOrdinalRank source x.val) ⟨q.val,hg⟩
    rw [h g] at e
    exact le_trans e (Ordinal.le_iSup (fun g : Nat=>gradeNorm (g+2)) g)
  · apply Ordinal.iSup_le
    intro g
    rw [←h g]
    apply Ordinal.iSup_le
    intro q
    exact Ordinal.le_iSup (fun x : {x : State // ∃ g : Nat,GradeRoot (g+2) x} =>
      sourceOrdinalRank source x.val) ⟨q.val,⟨g,q.property⟩⟩

#print axioms sourceAllGradesCalibrationOfCompiler

end
end NativeLongAsk.HistoricalQuietGraph
