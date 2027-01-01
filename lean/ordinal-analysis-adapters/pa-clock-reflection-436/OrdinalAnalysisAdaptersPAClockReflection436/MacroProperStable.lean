import OrdinalAnalysisAdaptersPAClockReflection436.MacroProperShape
import OrdinalAnalysisAdaptersPAClockReflection436.ResourceMembers
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 300000
namespace PALogic.Spec.PA.Signed.NormalizedMacro
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.MacroPrefix
open PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
open PALogic.Spec.PA.Signed.Preproof
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] rulePR canonicalReplyPR

def selectedRule (m:SourceMacro)(s i:M):M:=ruleM m.rawFamily s (canonicalReply m.rawFamily s i)
theorem selectedTag (m:SourceMacro)(s i:M)(h:Valid m.rawFamily s):rtag (selectedRule m s i)=tagM m.rawFamily s i:=canonicalTag m s i h

theorem selectedStable (m:SourceMacro)(s i j:M)(h:Valid m.rawFamily s):stableRule (selectedRule m s i) (selectedRule m s j):=by
  let f:=m.rawFamily
  let c:=canonicalReply f s i
  let d:=canonicalReply f s j
  have ts:=tagStable f m.stable s c d h
  change stableRule (ruleM f s c) (ruleM f s d)
  refine ⟨ts,fun _ _=>principalStable f m.law s c d h,?_,?_⟩
  · intro t;exact existWitnessStable f m.law m.stable s c d h t
  · intro t
    have ti:tagM f s i=lit 2∨tagM f s i=lit 5:=canonicalTag m s i h ▸ t
    have cd:c=d:=canonicalUnaryStable m s i j h ti
    rw [cd]

theorem selectedShape (m:SourceMacro)(s i q:M)(h:Valid m.rawFamily s)(endEq:Preproof.endM q=endM m.rawFamily s):
    ruleShape q i (selectedRule m s i):=by
  let f:=m.rawFamily
  let c:=canonicalReply f s i
  let r:=selectedRule m s i
  have shape:ruleShape q c r:=macroRuleShape m s c q h endEq
  have tags:=normalizedTags m s i h
  have t:rtag r=tagM f s i:=selectedTag m s i h
  by_cases u:tagM f s i=lit 2∨tagM f s i=lit 5
  · have n0:rtag r≠Z:=by rw [t];rcases u with e|e <;> rw [e] <;> first | exact nonzeroLit 2 (by decide) | exact nonzeroLit 5 (by decide)
    have n6:rtag r≠lit 6:=by rw [t];rcases u with e|e <;> rw [e] <;> first | exact litNe 2 6 (by decide) | exact litNe 5 6 (by decide)
    have n7:rtag r≠lit 7:=by rw [t];rcases u with e|e <;> rw [e] <;> first | exact litNe 2 7 (by decide) | exact litNe 5 7 (by decide)
    have sh:=(tagLogicalShape _ _ _ n0 n6 n7).mp shape
    apply (tagLogicalShape _ _ _ n0 n6 n7).mpr
    refine ⟨sh.1,?_⟩
    rcases u with e|e
    · have te:=t.trans e
      simpa only [te,show (lit 2:M)≠O from litNe 2 1 (by decide),ite_false,ite_true] using sh.2
    · have te:=t.trans e
      simpa only [te,show (lit 5:M)≠O from litNe 5 1 (by decide),litNe 5 2 (by decide),litNe 5 3 (by decide),litNe 5 4 (by decide),ite_false,ite_true] using sh.2
  · have e:c=i:=canonicalReplyOther f s i (fun h=>u (.inl h)) (fun h=>u (.inr h))
    rwa [e] at shape

theorem selectedResource (cap:PR 1)(m:SourceMacro)(s i q:M)(h:Valid m.rawFamily s)(endEq:Preproof.endM q=endM m.rawFamily s):
    resourceRule cap q (selectedRule m s i):=by
  unfold resourceRule
  refine ⟨?_,?_⟩
  · intro t
    have e:=existentialMarker m.rawFamily m.law s (canonicalReply m.rawFamily s i) h t
    change member (pairN (lit 3) (rwitness (selectedRule m s i))) (endM m.rawFamily s) at e
    have b:=resourceMemberBound _ _ e
    rw [←endEq] at b
    exact leTrans b (coreCapEnd _ _)
  · intro t
    rw [selectedTag m s i h] at t
    rcases normalizedTags m s i h with e|e|e|e|e <;> first | exact False.elim (litNe 1 6 (by decide) (e.symm.trans t)) | exact False.elim (litNe 2 6 (by decide) (e.symm.trans t)) | exact False.elim (litNe 3 6 (by decide) (e.symm.trans t)) | exact False.elim (litNe 4 6 (by decide) (e.symm.trans t)) | exact False.elim (litNe 5 6 (by decide) (e.symm.trans t))

theorem selectedRankStable (m:SourceMacro)(s i j:M)(h:Valid m.rawFamily s)(n:rtag (selectedRule m s i)≠lit 3):
    equalRank m.rawFamily s (canonicalReply m.rawFamily s i)=equalRank m.rawFamily s (canonicalReply m.rawFamily s j):=by
  rcases normalizedTags m s i h with e|e|e|e|e
  · exact binaryRankEqual m.rawFamily m.stable _ _ _ h (.inl ((canonicalTag m s i h).trans e))
  · rw [canonicalUnaryStable m s i j h (.inl e)]
  · exact False.elim (n ((selectedTag m s i h).trans e))
  · exact binaryRankEqual m.rawFamily m.stable _ _ _ h (.inr ((canonicalTag m s i h).trans e))
  · rw [canonicalUnaryStable m s i j h (.inr e)]
#print axioms selectedShape
#print axioms selectedStable
#print axioms selectedResource
#print axioms selectedRankStable
end PALogic.Spec.PA.Signed.NormalizedMacro
