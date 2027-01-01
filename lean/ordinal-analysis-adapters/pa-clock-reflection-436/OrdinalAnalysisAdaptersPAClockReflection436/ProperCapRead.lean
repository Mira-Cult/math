import OrdinalAnalysisAdaptersPAClockReflection436.ProperResourceCap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)

theorem capReadCore (leafCap leaf:PR 1)(q:M)(h:properCore leaf q):
    coreCap leafCap q=normMax (resourceBound (endM q)) (capExt leafCap q (coreCap leafCap)) := by
  rw [coreCapRaw]
  rcases properCoreRead leaf q h with
    ⟨t,_,_⟩ | ⟨t,l,_,_,_⟩ | ⟨t,l,r,_,_,_,_,_⟩ |
    ⟨t,l,_,_,_,_⟩ | ⟨t,l,r,_,_,_,_,_,_,_⟩ | ⟨t,l,_,_⟩ | ⟨t,_⟩
  · simp only [capExt,t,ite_true]
  · simp only [capExt,t,litNe 2 1 (by decide),ite_true,ite_false,capOld _ _ _ l]
  · simp only [capExt,t,litNe 3 1 (by decide),litNe 3 2 (by decide),ite_true,ite_false,capOld _ _ _ l,capOld _ _ _ r]
  · simp only [capExt,t,litNe 4 1 (by decide),litNe 4 2 (by decide),litNe 4 3 (by decide),ite_true,ite_false,capOld _ _ _ l]
  · simp only [capExt,t,litNe 5 1 (by decide),litNe 5 2 (by decide),litNe 5 3 (by decide),
      litNe 5 4 (by decide),ite_true,ite_false,capOld _ _ _ l,capOld _ _ _ r]
  · simp only [capExt,t,litNe 6 1 (by decide),litNe 6 2 (by decide),litNe 6 3 (by decide),
      litNe 6 4 (by decide),litNe 6 5 (by decide),ite_true,ite_false,capOld _ _ _ l]
  · simp only [capExt,t,litNe 7 1 (by decide),litNe 7 2 (by decide),litNe 7 3 (by decide),
      litNe 7 4 (by decide),litNe 7 5 (by decide),litNe 7 6 (by decide),ite_true,ite_false]

theorem capCut (leafCap leaf:PR 1)(q:M)(h:properCore leaf q)(t:tM q=lit 3):
    coreCap leafCap q=normMax (resourceBound (endM q))
      (normMax (cutResourceIndex (dM q)) (normMax (coreCap leafCap (lM q)) (coreCap leafCap (rM q)))) := by
  rw [capReadCore leafCap leaf q h]
  simp only [capExt,t,litNe 3 1 (by decide),litNe 3 2 (by decide),ite_true,ite_false]

theorem capInvert (leafCap leaf:PR 1)(q:M)(h:properCore leaf q)(t:tM q=lit 4):
    coreCap leafCap q=normMax (resourceBound (endM q))
      (normMax (uM q) (coreCap leafCap (lM q))) := by
  rw [capReadCore leafCap leaf q h]
  simp only [capExt,t,litNe 4 1 (by decide),litNe 4 2 (by decide),litNe 4 3 (by decide),ite_true,ite_false]

theorem capReduce (leafCap leaf:PR 1)(q:M)(h:properCore leaf q)(t:tM q=lit 5):
    coreCap leafCap q=normMax (resourceBound (endM q)) (normMax (coreCap leafCap (lM q)) (coreCap leafCap (rM q))) := by
  rw [capReadCore leafCap leaf q h]
  simp only [capExt,t,litNe 5 1 (by decide),litNe 5 2 (by decide),litNe 5 3 (by decide),litNe 5 4 (by decide),ite_true,ite_false]

theorem capElim (leafCap leaf:PR 1)(q:M)(h:properCore leaf q)(t:tM q=lit 6):
    coreCap leafCap q=normMax (resourceBound (endM q)) (coreCap leafCap (lM q)) := by
  rw [capReadCore leafCap leaf q h]
  simp only [capExt,t,litNe 6 1 (by decide),litNe 6 2 (by decide),litNe 6 3 (by decide),litNe 6 4 (by decide),
    litNe 6 5 (by decide),ite_true,ite_false]

theorem capAcc (leafCap leaf:PR 1)(q:M)(h:properCore leaf q)(t:tM q=lit 2):
    coreCap leafCap q=normMax (resourceBound (endM q)) (coreCap leafCap (lM q)) := by
  rw [capReadCore leafCap leaf q h]
  simp only [capExt,t,litNe 2 1 (by decide),ite_true,ite_false]

theorem capResource (leafCap leaf:PR 1)(q:M)(h:properCore leaf q)(t:tM q=lit 1):
    coreCap leafCap q=normMax (resourceBound (endM q)) (dM q) := by
  rw [capReadCore leafCap leaf q h]
  simp only [capExt,t,ite_true]

theorem capSource (leafCap leaf:PR 1)(q:M)(h:properCore leaf q)(t:tM q=lit 7):
    coreCap leafCap q=normMax (resourceBound (endM q)) (at1 leafCap q) := by
  rw [capReadCore leafCap leaf q h]
  simp only [capExt,t,litNe 7 1 (by decide),litNe 7 2 (by decide),litNe 7 3 (by decide),litNe 7 4 (by decide),
    litNe 7 5 (by decide),litNe 7 6 (by decide),ite_true,ite_false]

#print axioms capReadCore
#print axioms capCut
#print axioms capInvert
end PALogic.Spec.PA.Signed.Preproof
