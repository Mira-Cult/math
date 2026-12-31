import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HostRawBoundedPR
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open FiniteOrderAnalysis.HenkinCollapseNumericRules FiniteOrderAnalysis.HenkinCollapseNumericRows
open FiniteOrderAnalysis.HenkinBoundedPR
open ClassicalBuchholz.FullNumeric.ModelSyntax ClassicalBuchholz.RelativeNumeric.ModelSyntax
open scoped Aperture.PRA.Packed

theorem liveStepNewExact (K : Codes) (n : Nat) :
    liveAt K (n+1) n ↔ at2 (K.valid basePR) (row K n) n=1 ∧
      ∀ a, a < n → at2 K.support a n=1 → liveAt K n a := by
  rw [liveStepNew,show (1:Nat)=O by rfl,HenkinCollapseNumericRules.Model.admitEval]
  apply and_congr_right
  intro _
  change allNat (admitCheck K.support) n (push (row K n) (push n Fin.elim0))=1 ↔ _
  rw [(allNatExact _ _ n).2]
  apply forall_congr'
  intro a
  apply imp_congr_right
  intro _
  change at3 (admitCheck K.support) a (row K n) n=O ↔ _
  rw [HenkinCollapseNumericRules.Model.admitCheckEval]
  by_cases h:at2 K.support a n=O <;> simp only [h,ite_true,ite_false,true_implies,false_implies,liveAt]; rfl

def upperAt (K : Codes) (n b : Nat) := at3 (upperPR K.support (K.before basePR)) (row K n) n b=1

theorem upperAtExact (K : Codes) (n b : Nat) :
    upperAt K n b ↔ liveAt K n b ∧ at3 (K.before basePR) (row K n) n b=1 ∧
      ∀ a,a < n → at2 K.support a n=1→lessAt K n a b := by
  unfold upperAt
  rw [show (1:Nat)=O by rfl,HenkinCollapseNumericRules.Model.upperEval]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  change allNat (upperCheck K.support) n (push (row K n) (push n (push b Fin.elim0)))=1 ↔ _
  rw [(allNatExact _ _ n).2]
  apply forall_congr'
  intro a
  apply imp_congr_right
  intro _
  change at4 (upperCheck K.support) a (row K n) n b=O ↔ _
  rw [HenkinCollapseNumericRules.Model.upperCheckEval]
  by_cases h:at2 K.support a n=O <;> simp only [h,ite_true,ite_false,true_implies,false_implies,lessAt]; rfl

theorem cutAtExact (K : Codes) (n a : Nat) :
    cutAt K n a ↔ ∃ b,b < n ∧ upperAt K n b ∧ (b=a∨lessAt K n b a) := by
  unfold cutAt
  rw [show (1:Nat)=O by rfl,HenkinCollapseNumericRules.Model.cutEval]
  change ¬allNat (cutCheck K.support (K.before basePR)) n (push (row K n) (push n (push a Fin.elim0)))=1 ↔ _
  rw [(allNatExact _ _ n).2]
  push Not
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  change ¬at4 (cutCheck K.support (K.before basePR)) b (row K n) n a=O ↔ _
  rw [HenkinCollapseNumericRules.Model.cutCheckEval,not_not]
  rfl

#print axioms liveStepNewExact
#print axioms upperAtExact
#print axioms cutAtExact
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

