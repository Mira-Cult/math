-- Search terms · failure of initiality | empty inclusion | decorated clock
import FiniteOrderCollapsing.ClockNativeOperators
import OrdinalAnalysis.NormalOperators

/-! A fixed-width inclusion into a grade can be initial while change
of the decorating order fails to preserve an initial embedding.
In the first width block the empty history has a predecessor using
the first new decoration. -/
set_option autoImplicit false
namespace FiniteTrace.ClockNative
open OrdinalAnalysis OrdinalAnalysis.Capability.Operator

private def emptyInclusion :
    RelationalEmbedding (RelationalOrder.finite 0) RelationalOrder.singleton.{0} where
  embed i := Fin.elim0 i.down
  injective i := Fin.elim0 i.down
  exact i := Fin.elim0 i.down

private theorem firstDigit (g : Nat) : clockLanguage g 0 [1] := by
  apply (clockLanguage_exact g 0 [1]).mpr
  unfold Aperture.Graded.cap Aperture.Graded.start
  erw [Aperture.Graded.unfoldBranch]
  simp only [Bool.true_or, ↓reduceIte, Aperture.KB.valid]

theorem notInitialPreservation (g : Nat) : ¬ InitialEmbeddingPreservation (clockOperator.{0} g) := by
  intro h
  have init := h emptyInclusion (fun i => Fin.elim0 i.down)
  let x : ((clockOperator.{0} g).obj (RelationalOrder.finite 0)).Carrier :=
    ⟨⟨true⟩, ⟨⟨0⟩, ⟨⟨false⟩, ⟨[], (clockLanguage_exact g 0 []).mpr (by cases Aperture.Graded.cap g 0 true <;> rfl)⟩⟩⟩⟩
  let y : ((clockOperator.{0} g).obj RelationalOrder.singleton).Carrier :=
    ⟨⟨true⟩, ⟨⟨0⟩, ⟨⟨false⟩, ⟨[⟨[⟨()⟩], List.pairwise_singleton _ _⟩], firstDigit g⟩⟩⟩⟩
  have below : ((clockOperator.{0} g).obj RelationalOrder.singleton).lt y
      (((clockOperator.{0} g).map emptyInclusion).embed x) :=
    .right _ (.right _ (.right _ True.intro))
  have hy := ((clockOperatorDilator.{0} g).support.range emptyInclusion y).mp (init x y below)
  obtain ⟨i, _⟩ := hy ⟨()⟩ (.head _)
  exact Fin.elim0 i.down

theorem notNormal (g : Nat) (S : FiniteSupport (clockOperator.{0} g))
    (m : FunctorEmbedding OrderFunctor.idFunctor (clockOperator.{0} g)) :
    ¬ NormalSupportCut (clockOperator.{0} g) S m :=
  fun h => notInitialPreservation g h.initialPreservation

end FiniteTrace.ClockNative
