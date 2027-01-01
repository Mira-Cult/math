import OrdinalAnalysisAdaptersPAClockReflection436.ResourceTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

theorem absentRangeMember (m i:M)(h:i≤ₚm):member (pairN (lit 3) i) (absentRangeM m):=by
  apply Model.induction (fun k:M=>i≤ₚk→member (pairN (lit 3) i) (absentRangeM k))
    (by unfold member absentRangeM;pra_matrix)
  · intro h
    unfold LEq at h;rw [subZ] at h
    rw [h,absentRangeZero];exact memberHead _ _
  · intro k ih le
    rw [absentRangeSucc]
    rcases ltOrEq le with lt|eq
    · exact memberTail _ _ _ (ih (lePred lt))
    · rw [eq];exact memberHead _ _
  · exact h

theorem absentRangeBound (m:M):resourceBound (absentRangeM m)≤ₚnormMax O m:=by
  have e(k:M):at2 (normMaxPR (.proj 0) (.proj 1)) O k=normMax O k:=by unfold at2;rw [normMaxExact,Equations.proj,Equations.proj];rfl
  rw [←e]
  apply Model.induction (fun k:M=>resourceBound (absentRangeM k)≤ₚat2 (normMaxPR (.proj 0) (.proj 1)) O k)
    (by unfold resourceBound absentRangeM;pra_matrix)
  · rw [e,absentRangeZero,resourceCons,fstPair,ite_eq_left rfl,sndPair,resourceZero,maxRight _ _ (leZ _),maxLeft _ _ (leZ _)]
    exact leR _
  · intro k ih
    rw [e] at ih ⊢
    rw [absentRangeSucc,resourceCons,fstPair,ite_eq_left rfl,sndPair]
    refine (normMaxLe _ _ _).mpr ⟨((normMaxLe _ _ _).mp (leR _)).2,leTrans ih ?_⟩
    exact (normMaxLe _ _ _).mpr ⟨((normMaxLe _ _ _).mp (leR _)).1,
      leTrans (leStep _) ((normMaxLe _ _ _).mp (leR _)).2⟩

/-- Every member of the literal initial side roster is an absence.
The property is QF after parameterizing by the candidate literal. -/
theorem absentRangeOnly (m a:M)(h:member a (absentRangeM m)):F a=lit 3:=by
  apply Model.induction (fun k:M=>member a (absentRangeM k)→F a=lit 3)
    (by unfold member absentRangeM;pra_matrix)
  · rw [absentRangeZero,memberCons]
    intro e
    rcases e with e|e
    · rw [←e,fstPair]
    · rw [memberExact,deleteZero] at e;exact False.elim (e rfl)
  · intro k ih
    rw [absentRangeSucc,memberCons];intro e
    rcases e with e|e
    · rw [←e,fstPair]
    · exact ih e
  · exact h

#print axioms absentRangeMember
#print axioms absentRangeBound
#print axioms absentRangeOnly
end PALogic.Spec.PA.Signed.Preproof
