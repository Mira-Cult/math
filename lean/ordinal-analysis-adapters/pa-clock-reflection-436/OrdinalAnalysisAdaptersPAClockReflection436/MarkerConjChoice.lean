import OrdinalAnalysisAdaptersPAClockReflection436.MarkerPrincipalTag
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.Signed
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)

theorem rowConjChoiceBit (r:Row)(e:M)(h:r.plan.kind=1):at1 r.plan.choosePR e=Z∨at1 r.plan.choosePR e=O:=by
  rcases r with ⟨off,s,p,P⟩
  cases P <;> try (simp [Plan.kind] at h)
  case impNeg P Q=>
    change at1 (Plan.choosePR (.impNeg P Q)) e=Z∨at1 (Plan.choosePR (.impNeg P Q)) e=O
    unfold Plan.choosePR at1
    simp only [eqIfE',constE,Equations.zero]
    split
    · exact .inl rfl
    · exact .inr rfl
theorem graphConjChoiceBit (g:M)(hg:at1 (markGuardPR goalRows) g=O)
    (h:at1 (markKindPR goalRows) g=lit 1):at1 (markChoicePR goalRows) g=Z∨at1 (markChoicePR goalRows) g=O:=by
  obtain ⟨r,hr,eq,_⟩:=markAdmitted goalRows g hg
  have nd:(goalRows.map Row.label).Nodup:=by unfold goalRows;rw [rowLabels];exact List.nodup_range'
  have h1:at1 (markKindPR goalRows) g=lit r.plan.kind:=by conv_lhs=>rw [eq];rw [markKindAt _ nd _ hr]
  have hc:at1 (markChoicePR goalRows) g=at1 r.plan.choosePR (G g):=by conv_lhs=>rw [eq];rw [markChoiceAt _ nd _ hr]
  rw [hc]
  exact rowConjChoiceBit _ _ (litInjective _ _ (h1.symm.trans h))
theorem goalConjChoiceBit (f n m k:M)(hg:at3 goalMarkGuardPR (pairN f n) m k=O)
    (h:at1 goalMarkKindPR m=lit 1):at1 goalMarkChoicePR m=Z∨at1 goalMarkChoicePR m=O:=by
  rcases guardAdmitted _ _ _ _ hg with ⟨g,rfl,bad,_⟩|⟨tag,ht,z,rfl,_,_,_⟩
  · rw [kindGraphMark] at h
    rw [choiceGraphMark];exact graphConjChoiceBit _ bad h
  · rcases tag with _|tag
    · rw [kindEntry0] at h
      exact False.elim (litNe 3 1 (by decide) h)
    rcases tag with _|tag
    · rw [kindDispatch] at h;unfold entryMark at h
      rw [fstPair,ite_eq_right (litNe 1 0 (by decide)),ite_eq_left rfl] at h
      exact False.elim (litNe 5 1 (by decide) h)
    rcases tag with _|tag
    · rw [kindDispatch] at h;unfold entryMark at h
      rw [fstPair,ite_eq_right (litNe 2 0 (by decide)),ite_eq_right (litNe 2 1 (by decide)),ite_eq_left rfl] at h
      exact False.elim (litNe 4 1 (by decide) h)
    rcases tag with _|tag
    · rw [kindDispatch] at h;unfold entryMark at h
      rw [fstPair,ite_eq_right (litNe 3 0 (by decide)),ite_eq_right (litNe 3 1 (by decide)),ite_eq_right (litNe 3 2 (by decide)),ite_eq_left rfl] at h
      exact False.elim (litNe 5 1 (by decide) h)
    · omega
#print axioms goalConjChoiceBit
end PALogic.Spec.PA.Signed.FalsePlan
