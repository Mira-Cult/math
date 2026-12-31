import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HostRawRows
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option linter.unusedSimpArgs false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Code
open FiniteOrderAnalysis.HenkinCollapseNumericRules FiniteOrderAnalysis.HenkinCollapseNumericRows
open ClassicalBuchholz.FullNumeric.ModelSyntax ClassicalBuchholz.RelativeNumeric.ModelSyntax
open ClassicalBuchholz.RelativeWordHost (natPackedLT)
open scoped Aperture.PRA.Packed

theorem lessStepOld (K : Codes) (n a b : Nat) (ha : a<n) (hb : b<n)
    (la : liveAt K n a) (lb : liveAt K n b) :
    lessAt K (n+1) a b↔lessAt K n a b := by
  unfold lessAt
  rw [HenkinCollapseNumericRules.Model.beforeEval,HenkinCollapseNumericRules.Model.beforeEval]
  by_cases e:a=b
  · simp only [e,ite_true]
  · rw [ite_eq_right e,ite_eq_right e,rowStep K n a b (by omega) (by omega)]
    unfold Codes.rule
    rw [show (1:Nat)=O by rfl,HenkinCollapseNumericRules.Model.ruleEval,rowFirst]
    change at2 livePR (row K n) a=O at la
    change at2 livePR (row K n) b=O at lb
    have na:a≠n:=by omega
    have nb:b≠n:=by omega
    simp only [la,lb,na,nb,true_and,false_and,and_false,or_false]

def cutAt (K : Codes) (n b : Nat) := at3 (cutPR K.support (K.before basePR)) (row K n) n b=1

theorem lessNewLeft (K : Codes) (n b : Nat) (hb : b<n)
    (lb : liveAt K n b) (ln : liveAt K (n+1) n) :
    lessAt K (n+1) n b↔cutAt K n b := by
  unfold lessAt cutAt
  have ne:n≠b:=by omega
  rw [HenkinCollapseNumericRules.Model.beforeEval,ite_eq_right ne,rowStep K n n b (by omega) (by omega)]
  unfold Codes.rule
  rw [show (1:Nat)=O by rfl,HenkinCollapseNumericRules.Model.ruleEval,rowFirst]
  have nn:¬liveAt K n n:=fun h=>(Nat.lt_irrefl n) (liveBound K n n h)
  have lnew:=(liveStepNew K n).mp ln
  change ¬at2 livePR (row K n) n=O at nn
  change at2 livePR (row K n) b=O at lb
  change at2 (admitPR K.support (K.valid basePR)) (row K n) n=O at lnew
  simp only [nn,lb,lnew,ne,Ne.symm ne,false_and,and_false,false_or,true_and,or_false]

theorem lessNewRight (K : Codes) (n a : Nat) (ha : a<n)
    (la : liveAt K n a) (ln : liveAt K (n+1) n) :
    lessAt K (n+1) a n↔¬cutAt K n a := by
  unfold lessAt cutAt
  have ne:a≠n:=by omega
  rw [HenkinCollapseNumericRules.Model.beforeEval,ite_eq_right ne,rowStep K n a n (by omega) (by omega)]
  unfold Codes.rule
  rw [show (1:Nat)=O by rfl,HenkinCollapseNumericRules.Model.ruleEval,rowFirst]
  have nn:¬liveAt K n n:=fun h=>(Nat.lt_irrefl n) (liveBound K n n h)
  have lnew:=(liveStepNew K n).mp ln
  change ¬at2 livePR (row K n) n=O at nn
  change at2 livePR (row K n) a=O at la
  change at2 (admitPR K.support (K.valid basePR)) (row K n) n=O at lnew
  simp only [nn,la,lnew,ne,Ne.symm ne,false_and,and_false,false_or,true_and,or_false]

#print axioms lessStepOld
#print axioms lessNewLeft
#print axioms lessNewRight
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

