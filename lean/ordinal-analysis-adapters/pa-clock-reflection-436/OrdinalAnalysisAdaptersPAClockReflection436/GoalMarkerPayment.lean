import OrdinalAnalysisAdaptersPAClockReflection436.GoalMarkerLocal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.Signed.Preproof (power3 power3Growth power3Mono)
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)

theorem resourceChoiceReady (i k B c:M)(hi:i≤ₚk)(hB:lit 4≤ₚB)
    (ready:markerReserve B k≤ₚc):
    i≤ₚc∧power3 (S i)≤ₚc∧timesM (lit 12) (S (i⊕ₚB))≤ₚc:=by
  let d:=power3 (timesM B (S k))
  have one:O≤ₚB:=leTrans (show (O:M)≤ₚlit 4 from leSucc (leZ _)) hB
  have h:S k≤ₚtimesM B (S k):=by
    have h:=mulMLe O B (S k) one
    rw [mulMOneLeft] at h;exact h
  have upper:S i≤ₚd:=leTrans (leSucc hi) (leTrans h (leTrans (leStep _) (power3Growth _)))
  have bound:power3 (S i)≤ₚc:=leTrans
    (power3Mono _ _ (leTrans upper (leTrans (leParts d B) (leStep _)))) ready
  exact ⟨leTrans (leStep _) (leTrans (leStep _) (leTrans (power3Growth (S i)) bound)),
    bound,coefficientReserve _ _ _ _ (leTrans (leStep _) upper) hB ready⟩

/-- Source universal query choice is a genuine affordable numerical
selection. The initial requested input is bounded by the source cap;
all subsequent graph selections are bounded by actual fixed terms. -/
theorem goalMarkQueryReady (f n m k B c:M)(h:at3 goalMarkGuardPR (pairN f n) m k=O)
    (kind:at1 goalMarkKindPR m=lit 3)
    (weight:lit (formWeight goalGraph)≤ₚB)(hB:lit 4≤ₚB)
    (ready:markerReserve B k≤ₚc):
    let i:=at1 goalMarkChoicePR m
    i≤ₚc∧power3 (S i)≤ₚc∧timesM (lit 12) (S (i⊕ₚB))≤ₚc:=by
  dsimp only
  rcases guardAdmitted _ _ _ _ h with ⟨g,rfl,bad,env⟩|⟨tag,ht,z,rfl,hf,hn,hz⟩
  · rw [choiceGraphMark]
    rw [kindGraphMark] at kind
    have gr:=markChoiceReady goalPlan 0 goalPlanControlled g k B c bad kind env weight ready
    exact ⟨gr.1,gr.2.1,markChoiceCoefficient goalPlan 0 goalPlanControlled g k B c bad kind env weight hB ready⟩
  · rcases tag with _|tag
    · rw [choiceEntry0]
      exact resourceChoiceReady _ _ _ _ hn hB ready
    rcases tag with _|tag
    · rw [kindDispatch] at kind;unfold entryMark at kind
      rw [fstPair,ite_eq_right (litNe 1 0 (by decide)),ite_eq_left rfl] at kind
      exact False.elim (litNe 5 3 (by decide) kind)
    rcases tag with _|tag
    · rw [kindDispatch] at kind;unfold entryMark at kind
      rw [fstPair,ite_eq_right (litNe 2 0 (by decide)),ite_eq_right (litNe 2 1 (by decide)),ite_eq_left rfl] at kind
      exact False.elim (litNe 4 3 (by decide) kind)
    rcases tag with _|tag
    · rw [kindDispatch] at kind;unfold entryMark at kind
      rw [fstPair,ite_eq_right (litNe 3 0 (by decide)),ite_eq_right (litNe 3 1 (by decide)),ite_eq_right (litNe 3 2 (by decide)),ite_eq_left rfl] at kind
      exact False.elim (litNe 5 3 (by decide) kind)
    · omega

#print axioms goalMarkQueryReady
end PALogic.Spec.PA.Signed.FalsePlan
