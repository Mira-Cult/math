import OrdinalAnalysisAdaptersPAClockReflection436.ProperCapRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model PALogic.Spec.PA.Signed
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

theorem capCutEnd (A l r c:M)(hl:resourceBound l≤ₚc)(hr:resourceBound r≤ₚc):
    resourceBound (sequentCut A l r)≤ₚc := by
  have h:subSeq (sequentCut A l r) (appendM l r):=by
    intro p hp
    rcases (memberCut _ _ _ _).mp hp with ⟨hl,_⟩|⟨hr,_⟩
    · exact (memberAppend _ _ _).mpr (.inl hl)
    · exact (memberAppend _ _ _).mpr (.inr hr)
  have le:=resourceSubset _ _ h
  rw [resourceAppend] at le
  exact leTrans le ((normMaxLe _ _ _).mpr ⟨hl,hr⟩)

theorem capLogicalCut (cap leaf:PR 1)(A l r c:M)(h:properCore leaf (logicalCutM A l r))
    (ha:cutResourceIndex A≤ₚc)(hl:coreCap cap l≤ₚc)(hr:coreCap cap r≤ₚc):
    coreCap cap (logicalCutM A l r)≤ₚc := by
  have f:=nodeFields (lit 3:M) (sequentCut A (endM l) (endM r)) (appendM (ordM l) (consN Z Z))
    (normMax (cutRank A) (normMax (cutM l) (cutM r))) (normMax (accM l) (accM r)) A Z l r
  rw [←logicalCutExact] at f
  rw [capCut cap leaf _ h f.1]
  unfold dM lM rM
  rw [f.2.1,f.2.2.2.2.2.1,f.2.2.2.2.2.2.2.1,f.2.2.2.2.2.2.2.2]
  exact (normMaxLe _ _ _).mpr ⟨capCutEnd _ _ _ _ (leTrans (coreCapEnd _ _) hl)
    (leTrans (coreCapEnd _ _) hr),(normMaxLe _ _ _).mpr ⟨ha,(normMaxLe _ _ _).mpr ⟨hl,hr⟩⟩⟩

theorem capLogicalReduce (cap leaf:PR 1)(A l r c:M)(h:properCore leaf (logicalReduceM A l r))
    (hl:coreCap cap l≤ₚc)(hr:coreCap cap r≤ₚc):
    coreCap cap (logicalReduceM A l r)≤ₚc := by
  have f:=nodeFields (lit 5:M) (sequentCut A (endM l) (endM r)) (Aperture.PRA.LiteralDiagonal.Model.plusM (ordM l) (ordM r))
    (normMax (P (cutRank A)) (normMax (cutM l) (cutM r))) O A Z l r
  rw [←logicalReduceExact] at f
  rw [capReduce cap leaf _ h f.1]
  unfold lM rM
  rw [f.2.1,f.2.2.2.2.2.2.2.1,f.2.2.2.2.2.2.2.2]
  exact (normMaxLe _ _ _).mpr ⟨capCutEnd _ _ _ _ (leTrans (coreCapEnd _ _) hl)
    (leTrans (coreCapEnd _ _) hr),(normMaxLe _ _ _).mpr ⟨hl,hr⟩⟩

theorem capLogicalInvert (cap leaf:PR 1)(i B p c:M)(h:properCore leaf (logicalInvert i B p))
    (hi:i≤ₚc)(hp:coreCap cap p≤ₚc)(hb:F (branchOf B i)≠lit 3):
    coreCap cap (logicalInvert i B p)≤ₚc := by
  have f:=nodeFields (lit 4:M) (inversionEnd i B (endM p)) (ordM p) (cutM p) O B i p Z
  rw [←logicalInvertExact] at f
  rw [capInvert cap leaf _ h f.1]
  unfold uM lM
  rw [f.2.1,f.2.2.2.2.2.2.1,f.2.2.2.2.2.2.2.1]
  refine (normMaxLe _ _ _).mpr ⟨?_,(normMaxLe _ _ _).mpr ⟨hi,hp⟩⟩
  have sub:subSeq (inversionEnd i B (endM p)) (consN (pairN (lit 3) i) (consN (branchOf B i) (endM p))):=by
    intro x hx
    rcases (inversionEndMember _ _ _ _).mp hx with ⟨_,e⟩|e|⟨e,_⟩
    · exact (memberCons _ _ _).mpr (.inl e.symm)
    · exact (memberCons _ _ _).mpr (.inr ((memberCons _ _ _).mpr (.inl e.symm)))
    · exact (memberCons _ _ _).mpr (.inr ((memberCons _ _ _).mpr (.inr e)))
  exact leTrans (resourceUniversalBranch _ _ _ _ hb sub)
    ((normMaxLe _ _ _).mpr ⟨hi,leTrans (coreCapEnd _ _) hp⟩)

theorem capLogicalEliminate (cap leaf:PR 1)(p c:M)(h:properCore leaf (eliminate p))(hp:coreCap cap p≤ₚc):
    coreCap cap (eliminate p)≤ₚc := by
  have f:=nodeFields (lit 6:M) (endM p) (consN (ordM p) Z) (P (cutM p)) O Z Z p Z
  have e:eliminate p=nodeM (lit 6) (endM p) (consN (ordM p) Z) (P (cutM p)) O Z Z p Z:=by
    unfold eliminate eliminatePR omegaOrdinal at1
    simp only [nodeExact,oneE,twoE,Equations.proj,constE,Equations.zero,incE,pairE,predE];rfl
  rw [←e] at f
  rw [capElim cap leaf _ h f.1]
  unfold lM
  rw [f.2.1,f.2.2.2.2.2.2.2.1]
  exact (normMaxLe _ _ _).mpr ⟨leTrans (coreCapEnd _ _) hp,hp⟩

theorem capLogicalAcc (cap leaf:PR 1)(n s p c:M)(h:properCore leaf (actualAcc n s p))
    (hn:P n≤ₚc)(hp:coreCap cap p≤ₚc):coreCap cap (actualAcc n s p)≤ₚc := by
  have f:=nodeFields (lit 2:M) (accEnd n (endM p)) (Aperture.PRA.LiteralDiagonal.StepDown.topM s)
    (cutM p) (accM p) n s p Z
  rw [←actualAccExact] at f
  rw [capAcc cap leaf _ h f.1]
  unfold lM
  rw [f.2.1,f.2.2.2.2.2.2.2.1]
  refine (normMaxLe _ _ _).mpr ⟨?_,hp⟩
  unfold accEnd
  by_cases z:n=Z
  · rw [ite_eq_left z];exact leTrans (coreCapEnd _ _) hp
  · rw [ite_eq_right z,resourceCons,fstPair,ite_eq_left rfl,sndPair]
    exact (normMaxLe _ _ _).mpr ⟨hn,leTrans (coreCapEnd _ _) hp⟩

#print axioms capLogicalCut
#print axioms capLogicalReduce
#print axioms capLogicalInvert
#print axioms capLogicalEliminate
#print axioms capLogicalAcc
end PALogic.Spec.PA.Signed.Preproof
