import OrdinalAnalysis.Capability
import ParameterFreeReadersCoding.Descent

/-! Actual numerical history capabilities of the parameter-free reader.
There is no assumption of an ordinal-bound or a literal object-theory proof. -/

namespace OrdinalAnalysisAdapters.ParameterFree
open OrdinalAnalysis ParameterFreeReaders ParameterFreeReaders.Numeric
open Aperture.Bridge Aperture.Code

def historyOrder (p : PR 3) (t : Term) : Order Nat :=
  ⟨fun n => (decode (dispatch p) t n).isSome = true,
    fun a b => compare (dispatch p) t a b = true⟩

def decisions (p : PR 3) (t : Term) : DecisionOps (historyOrder p t) where
  legalCheck n := (decode (dispatch p) t n).isSome
  lessCheck := compare (dispatch p) t
  legalExact _ := Iff.rfl
  lessExact _ _ _ _ := Iff.rfl

theorem legal (p : PR 3) (t : Term) :
    Capability.Notation.LegalCheckExact (historyOrder p t) (decisions p t).legalCheck :=
  Capability.Notation.legalCheck_ofDecisionOps (decisions p t)

theorem comparison (p : PR 3) (t : Term) :
    Capability.Notation.ComparisonCheckExact (historyOrder p t) (decisions p t).lessCheck :=
  Capability.Notation.compareCheck_ofDecisionOps (decisions p t)

theorem historyWF (p : PR 3) {t : Term} {a : Ty} (h : Typed [] t a) :
    WellFoundedSpec (historyOrder p t) :=
  WellFoundedSpec.ofAmbient (compare_wf h (dispatch p))

theorem historyIrrefl (p : PR 3) (t : Term) :
    Capability.Notation.OrderIrreflexive (historyOrder p t) :=
  fun n _ => compare_irrefl (dispatch p) t n

theorem historyTrans (p : PR 3) (t : Term) :
    Capability.Notation.OrderTransitive (historyOrder p t) :=
  fun _ _ _ _ _ _ h k => compare_trans (dispatch p) t h k

theorem historyComparable (p : PR 3) (t : Term) :
    Capability.Notation.OrderComparable (historyOrder p t) := by
  intro a b _ _
  rcases compare_linear (dispatch p) t a b with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

def validBit (p : PR 3) (t : Term) : PR 1 :=
  chooseZero (legalPR p t) .zero (inc .zero)

private theorem unaryArgs (x : Nat) :
    (fun _ : Fin 1 => x) = cons x Fin.elim0 := by
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

private theorem binaryArgs (x y : Nat) :
    (fun i : Fin 2 => if i.val = 0 then x else y) = cons x (cons y Fin.elim0) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact Fin.cases rfl (fun k => Fin.elim0 k) j

def historyTypedPR (p : PR 3) (t : Term) :
    Operational.TypedNumericalOrder (historyOrder p t) PR (fun _ q => q.eval) id where
  legalProgram := validBit p t
  compareProgram := historyPR p t
  legalExact n := by
    change (validBit p t).eval (fun _ => n) = 1 ↔ _
    rw [unaryArgs]
    unfold validBit
    rw [runChoose]
    change (if unary (legalPR p t) n = 0 then 0 else 1) = 1 ↔
      (decode (dispatch p) t n).isSome = true
    by_cases h : unary (legalPR p t) n = 0
    · have e := (legalPRDecides p t n).mp h
      simp [h, e]
    · have e : decode (dispatch p) t n ≠ none :=
        fun z => h ((legalPRDecides p t n).mpr z)
      cases hd : decode (dispatch p) t n with
      | none => exact False.elim (e hd)
      | some u => simp [h]
  compareExact n m _ _ := by
    change (historyPR p t).eval (fun i => if i.val = 0 then n else m) = 1 ↔ _
    rw [binaryArgs]
    exact historyPRExact p t n m

def typedLegal (p : PR 3) (t : Term) :=
  Capability.Realization.typedLegal_ofTypedNumericalOrder (historyTypedPR p t)
def typedCompare (p : PR 3) (t : Term) :=
  Capability.Realization.typedCompare_ofTypedNumericalOrder (historyTypedPR p t)

theorem rootAcc (p : PR 3) {t : Term} {a : Ty} (h : Typed [] t a) :
    Capability.Reduction.RootedAccessibility (Step (dispatch p)) (.eval t [] .done) :=
  ⟨closedReader_accessible h (dispatch p)⟩

#print axioms historyWF
#print axioms legal
#print axioms comparison
#print axioms historyTrans
#print axioms historyIrrefl
#print axioms historyComparable
#print axioms typedLegal
#print axioms typedCompare
#print axioms rootAcc
end OrdinalAnalysisAdapters.ParameterFree
