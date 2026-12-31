import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HostRawRowCompare
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCombinedHostGrammar
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.PRA Aperture.PRA.Packed Aperture.Code
open FiniteOrderAnalysis.HenkinCollapseNumericRules FiniteOrderAnalysis.HenkinCollapseNumericRows
open ClassicalBuchholz.FullNumeric.ModelSyntax ClassicalBuchholz.RelativeNumeric.ModelSyntax
open ClassicalBuchholz.RelativeWordHost (natPackedLT)
open scoped Aperture.PRA.Packed
open ParameterFreeReaders.Buchholz (three)

theorem liveStable (K : Codes) (a n m : Nat) (ha : a<n) (hn : n≤m) :
    liveAt K m a↔liveAt K n a := by
  induction m with
  | zero=>omega
  | succ m ih=>
    by_cases h:n=m+1
    · subst n;rfl
    · have hm:n≤m:=by omega
      exact (liveStepOld K m a (by omega)).trans (ih hm)

theorem lessStable (K : Codes) (a b n m : Nat) (ha : a<n) (hb : b<n) (hn : n≤m)
    (la : liveAt K n a) (lb : liveAt K n b) :
    lessAt K m a b↔lessAt K n a b := by
  induction m with
  | zero=>omega
  | succ m ih=>
    by_cases h:n=m+1
    · subst n;rfl
    · have hm:n≤m:=by omega
      exact (lessStepOld K m a b (by omega) (by omega) ((liveStable K a n m ha hm).mpr la)
        ((liveStable K b n m hb hm).mpr lb)).trans (ih hm)

theorem admittedBirth (K : Codes) (a : Nat) : admitted K a↔liveAt K (a+1) a := by
  unfold admitted admissionPR liveAt row
  change at1 (three lookupPR (one (parameterPR K.rule) (inc (.proj 0))) (.proj 0) (.proj 0)) a=1 ↔ _
  rw [HenkinCollapseNumericRules.Model.liveEval]
  unfold at1
  rw [threeE]
  simp only [oneE,incE,Equations.proj,Aperture.PRA.push,Fin.cases_zero]
  rfl

theorem admittedAt (K : Codes) (a n : Nat) (ha : a<n) : admitted K a↔liveAt K n a :=
  (admittedBirth K a).trans (liveStable K a (a+1) n (by omega) (by omega)).symm

def paddedAt (K : Codes) (n a b : Nat) :=
  (liveAt K n a∧liveAt K n b∧lessAt K n a b)∨
  (¬liveAt K n a∧(liveAt K n b∨¬liveAt K n b∧a<b))

theorem baseAt (K : Codes) (n a b : Nat) : at3 basePR (row K n) a b=1↔paddedAt K n a b := by
  rw [HenkinCollapseNumericRules.Model.baseEval,natPackedLT]
  unfold paddedAt liveAt lessAt
  rw [←show (O:Nat)=1 by rfl]
  by_cases ha:at2 livePR (row K n) a=O <;> by_cases hb:at2 livePR (row K n) b=O <;>
    by_cases e:a < b <;> simp [ha,hb,e,HenkinCollapseNumericRules.Model.zeroNotOne]

theorem finalEvalNat (rule : PR 3) (a b : Nat) :
    at2 (finalPR rule) a b=at3 basePR (HenkinCollapseNumericRows.Model.param rule (max a b+1)) a b := by
  unfold finalPR at2
  rw [threeE]
  simp only [oneE,incE,ltIfM,Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 2)=Fin.succ 0 by rfl,natPackedLT]
  have e : (if a < b then b else a)=max a b := by
    by_cases h:a < b
    · rw [ite_eq_left h,max_eq_right (Nat.le_of_lt h)]
    · rw [ite_eq_right h,max_eq_left (Nat.le_of_not_gt h)]
  rw [e]
  rfl

theorem beforeAt (K : Codes) (a b n : Nat) (ha : a<n) (hb : b<n) : before K a b↔paddedAt K n a b := by
  have h: max a b+1≤n:=by omega
  have aa : a<max a b+1:=by omega
  have bb : b<max a b+1:=by omega
  unfold before
  change at2 (finalPR K.rule) a b=1 ↔ _
  rw [finalEvalNat,show HenkinCollapseNumericRows.Model.param K.rule (max a b+1)=row K (max a b+1) by rfl,baseAt]
  unfold paddedAt
  have la:=liveStable K a (max a b+1) n aa h
  have lb:=liveStable K b (max a b+1) n bb h
  by_cases ea:liveAt K (max a b+1) a <;> by_cases eb:liveAt K (max a b+1) b
  · have e:=lessStable K a b (max a b+1) n aa bb h ea eb
    simp only [ea,eb,la.mpr ea,lb.mpr eb,e,true_and,not_true_eq_false,false_and,or_false]
  · have eb' : ¬liveAt K n b := fun v=>eb (lb.mp v)
    simp [ea,eb,la.mpr ea,eb']
  · have ea' : ¬liveAt K n a := fun v=>ea (la.mp v)
    simp [ea,eb,ea',lb.mpr eb]
  · have ea' : ¬liveAt K n a := fun v=>ea (la.mp v)
    have eb' : ¬liveAt K n b := fun v=>eb (lb.mp v)
    simp [ea,eb,ea',eb']

#print axioms admittedAt
#print axioms beforeAt
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

