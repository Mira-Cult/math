import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RelativeLiteralNNF
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert
open L2Logic.Pi11CA0.Accessibility
open _root_.ParameterFreeReaders.Buchholz.ID.ND (relationOperator)
variable {T : L2Form→Prop} {base : List L2Form}

theorem relativeRelationClosure (p : PR 2) (op : PR 3) (B : Bank) (i : Nat) (R : Formula)
    (hR : R.lower i) (scope : ∀ k∈R.free,k<2) (hOp : B.operator i=relationOperator i R)
    (hRow : ∀ Γ,HasSupport T base Γ→Deriv T Γ (rowSpec (runtimeRowData p op i R hR))) (t : NTerm) :
    RelativeSequent T p op base [((B.operator i).at t).neg,.row i t true] := by
  intro n ts Γ hs h
  have a : Deriv T Γ (litFormula p op ts ((B.operator i).at t)) :=
    (FormEquiv.doubleNeg _).mp ((nnfNeg (T:=T) p op ((B.operator i).at t) n ts).neg.mp (h _ (by simp)))
  rw [hOp] at a
  exact literalBot (relationRowClosure p op i R hR scope Γ (hRow Γ hs) ts t a) (h (.row i t true) (by simp))

theorem relativeRelationLeast (p : PR 2) (op : PR 3) (B : Bank) (i : Nat) (R : Formula)
    (hR : R.lower i) (scope : ∀ k∈R.free,k<2) (hOp : B.operator i=relationOperator i R)
    (hRow : ∀ Γ,HasSupport T base Γ→Deriv T Γ (rowSpec (runtimeRowData p op i R hR))) (F : Formula) (t : NTerm) :
    RelativeSequent T p op base [.row i t false,B.closureFailure i F,F.at t] := by
  intro n ts Γ hs h
  have m : Deriv T Γ (litFormula p op ts (.row i t true)) :=
    (FormEquiv.doubleNeg _).mp ((nnfNeg (T:=T) p op (.row i t true) n ts).neg.mp (h (.row i t false) (by simp)))
  have noF := h (B.closureFailure i F) (by simp)
  rw [Bank.closureFailure,hOp] at noF
  exact literalBot (relationRowLeast p op i R hR scope F t ts Γ (hRow Γ hs) m noF) (h (F.at t) (by simp))

#print axioms relativeRelationClosure
#print axioms relativeRelationLeast
end ParameterFreeReaders.Buchholz.ID.Candidates
