import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCombinedStock
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RelativeWordHost
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Code
open FiniteOrderAnalysis.HenkinCollapseNumericRules
open FiniteOrderAnalysis.HenkinCollapseNumericRows
open FiniteOrderAnalysis.HenkinBoundedPR
open ClassicalBuchholz.FullNumeric.ModelSyntax ClassicalBuchholz.RelativeNumeric.ModelSyntax
open ClassicalBuchholz.RelativeWordHost (natPackedLT)
open scoped Aperture.PRA.Packed
abbrev row (K : Codes) (n : Nat) := HenkinCollapseNumericRows.Model.param K.rule n
def liveAt (K : Codes) (n a : Nat) := at2 livePR (row K n) a=1
def lessAt (K : Codes) (n a b : Nat) := at3 beforePR (row K n) a b=1

theorem rowFirst (K : Codes) (n : Nat) : Packed.F (row K n)=n := by
  unfold row
  rw [HenkinCollapseNumericRows.Model.paramExact,fstPair]

theorem rowOutside (K : Codes) (n a b : Nat) (h : ¬a<n ∨ ¬b<n) :
    at3 lookupPR (row K n) a b=0 := by
  change HenkinCollapseNumericRows.Model.lookup (row K n) a b=0
  unfold row
  rw [HenkinCollapseNumericRows.Model.paramExact,HenkinCollapseNumericRows.Model.lookupExact,natPackedLT,natPackedLT]
  rcases h with h|h
  · rw [ite_eq_right h];rfl
  · by_cases ha:a<n <;> simp only [ha,h,ite_false,ite_true] <;> rfl

theorem liveBound (K : Codes) (n a : Nat) (h : liveAt K n a) : a<n := by
  by_contra hn
  unfold liveAt at h
  rw [HenkinCollapseNumericRules.Model.liveEval,rowOutside K n a a (.inl hn)] at h
  contradiction

theorem rowStep (K : Codes) (n a b : Nat) (ha : a<n+1) (hb : b<n+1) :
    at3 lookupPR (row K (n+1)) a b=at3 K.rule (row K n) a b :=
  HenkinCollapseNumericRows.Model.lookupSucc K.rule n a b ((natPackedLT _ _).mpr ha) ((natPackedLT _ _).mpr hb)

theorem liveStepOld (K : Codes) (n a : Nat) (ha : a<n) :
    liveAt K (n+1) a↔liveAt K n a := by
  unfold liveAt
  rw [HenkinCollapseNumericRules.Model.liveEval,rowStep K n a a (by omega) (by omega)]
  unfold Codes.rule
  rw [show (1:Nat)=O by rfl,HenkinCollapseNumericRules.Model.ruleEval,rowFirst]
  have ne:a≠n:=by omega
  simp only [ne,false_and,and_false,or_false]
  rw [HenkinCollapseNumericRules.Model.liveEval]
  tauto

theorem liveStepNew (K : Codes) (n : Nat) :
    liveAt K (n+1) n↔at2 (admitPR K.support (K.valid basePR)) (row K n) n=1 := by
  unfold liveAt
  rw [HenkinCollapseNumericRules.Model.liveEval,rowStep K n n n (by omega) (by omega)]
  unfold Codes.rule
  rw [show (1:Nat)=O by rfl,HenkinCollapseNumericRules.Model.ruleEval,rowFirst]
  have hn:¬liveAt K n n:=fun h=>(Nat.lt_irrefl n) (liveBound K n n h)
  change ¬(at2 livePR (row K n) n=O) at hn
  simp only [hn,false_and,and_false,false_or,true_and,or_true,true_or,and_true]

#print axioms liveStepNew
#print axioms liveStepOld
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

