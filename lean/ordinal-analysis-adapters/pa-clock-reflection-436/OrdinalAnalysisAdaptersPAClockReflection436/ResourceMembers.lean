import OrdinalAnalysisAdaptersPAClockReflection436.ResourceTransport
import OrdinalAnalysisAdaptersPAClockReflection436.LogicalInversion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.LiteralDiagonal.Model
open PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

def resourceMemberCheck :PR 2 :=
  let w:=PR.proj (0:Fin 2)
  let i:=PR.proj (1:Fin 2)
  eqIf (two memberPR' (absentPR i) w) (constant 1)
    (ltIf (one resourceBoundPR w) i .zero (constant 1)) (constant 1)

theorem resourceMemberExact (w i:M):at2 resourceMemberCheck w i=O↔
    (member (pairN (lit 3) i) w→i≤ₚresourceBound w) := by
  unfold resourceMemberCheck at2
  rw [eqIfE']
  simp only [twoE,oneE,Equations.proj,absentPR,pairE,constE]
  change (if member (pairN (lit 3) i) w then eval (ltIf (one resourceBoundPR (.proj 0)) (.proj 1) .zero (constant 1)) _ else O)=O↔_
  by_cases h:member (pairN (lit 3) i) w
  · rw [ite_eq_left h]
    by_cases lt:resourceBound w<ₚi
    · rw [ltIfYes]
      · rw [Equations.zero]
        exact ⟨fun z=>False.elim (Equations.nz _ z.symm),fun q=>False.elim (notLT _ (leTrans lt (q h)))⟩
      · rw [oneE,Equations.proj,Equations.proj];exact lt
    · have le:i≤ₚresourceBound w:=(leOrLt _ _).resolve_right lt
      rw [ltIfNo]
      · rw [constE];exact ⟨fun _ _=>le,fun _=>rfl⟩
      · rw [oneE,Equations.proj,Equations.proj];exact le
  · rw [ite_eq_right h]
    exact ⟨fun _ q=>False.elim (h q),fun _=>rfl⟩
theorem resourceMemberBound (w i:M)(h:member (pairN (lit 3) i) w):i≤ₚresourceBound w := by
  apply (resourceMemberExact w i).mp _ h
  apply strongBool resourceMemberCheck i
  intro w ih
  apply (resourceMemberExact w i).mpr
  intro h
  rcases splitWord w with z|⟨a,r,eq⟩
  · rw [z] at h;exact False.elim (memberZero _ h)
  · rw [eq,memberCons] at h
    rw [eq,resourceCons]
    rcases h with e|mem
    · rw [e,fstPair,sndPair,ite_eq_left rfl]
      exact ((normMaxLe _ _ _).mp (leR _)).1
    · have le:=(resourceMemberExact r i).mp (ih r (eq ▸ consGrows a r)) mem
      by_cases t:F a=lit 3
      · rw [ite_eq_left t];exact leTrans le ((normMaxLe _ _ _).mp (leR _)).2
      · rw [ite_eq_right t];exact le

def resourceWitnessCheck :PR 1 :=
  let w:=PR.proj (0:Fin 1)
  let k:=one resourceBoundPR w
  ltIf (constant 1) k (two memberPR' (absentPR k) w) (constant 1)
theorem resourceWitnessExact (w:M):at1 resourceWitnessCheck w=O↔
    (O<ₚresourceBound w→member (pairN (lit 3) (resourceBound w)) w) := by
  unfold resourceWitnessCheck at1
  by_cases h:O<ₚresourceBound w
  · rw [ltIfYes]
    · simp only [twoE,oneE,Equations.proj,absentPR,pairE,constE]
      change member (pairN (lit 3) (resourceBound w)) w↔_
      exact ⟨fun q _=>q,fun q=>q h⟩
    · rw [oneE,Equations.proj,constE];exact h
  · rw [ltIfNo]
    · rw [constE];exact ⟨fun _ q=>False.elim (h q),fun _=>rfl⟩
    · rw [oneE,Equations.proj,constE];exact (leOrLt _ _).resolve_right h

theorem resourceWitness (w:M)(h:O<ₚresourceBound w):member (pairN (lit 3) (resourceBound w)) w := by
  apply (resourceWitnessExact w).mp _ h
  apply strongBool1
  intro w ih
  apply (resourceWitnessExact w).mpr
  intro h
  rcases splitWord w with z|⟨a,r,eq⟩
  · rw [z,resourceZero] at h;exact False.elim (notLT _ h)
  · rw [eq,resourceCons] at h ⊢
    apply (memberCons _ _ _).mpr
    by_cases t:F a=lit 3
    · rw [ite_eq_left t] at h ⊢
      rcases leOrLt (G a) (resourceBound r) with le|lt
      · rw [maxRight _ _ le] at h ⊢
        exact .inr ((resourceWitnessExact r).mp (ih r (eq ▸ consGrows a r)) h)
      · rw [maxLeft _ _ (leTrans (leStep _) lt)] at h ⊢
        exact .inl (by rw [←t,decodePair])
    · rw [ite_eq_right t] at h ⊢
      exact .inr ((resourceWitnessExact r).mp (ih r (eq ▸ consGrows a r)) h)

theorem resourceSubset (a b:M)(h:subSeq a b):resourceBound a≤ₚresourceBound b := by
  rcases leOrLt (resourceBound a) O with le|lt
  · exact leTrans le (resourcePositive b)
  · exact resourceMemberBound b _ (h _ (resourceWitness a lt))

theorem resourcePrependMono (a w:M):resourceBound w≤ₚresourceBound (consN a w) := by
  rw [resourceCons]
  by_cases t:F a=lit 3
  · rw [ite_eq_left t];exact ((normMaxLe _ _ _).mp (leR _)).2
  · rw [ite_eq_right t];exact leR _

theorem resourceInversion (i B w:M)(h:F B≠lit 3):resourceBound w≤ₚresourceBound (inversionEnd i B w) := by
  unfold inversionEnd
  by_cases tag:viewTag B i=lit 3
  · rw [ite_eq_left tag]
    have le:=resourcePrependMono (branchOf B i) (deleteM B w)
    rw [resourceDelete _ _ h] at le
    exact leTrans le (resourcePrependMono _ _)
  · rw [ite_eq_right tag]
    have le:=resourcePrependMono (branchOf B i) (deleteM B w)
    rw [resourceDelete _ _ h] at le
    exact le

theorem resourceRRight (A l r:M)(h:F A≠lit 3)(h':F (flipM A)≠lit 3):
    resourceBound (endM r)≤ₚresourceBound (endM (logicalReduceM A l r)) := by
  rw [(logicalReduceFields _ _ _).1,resourceCut _ _ _ h h']
  exact ((normMaxLe _ _ _).mp (leR _)).2
#print axioms resourceMemberBound
#print axioms resourceWitness
#print axioms resourceSubset
#print axioms resourceInversion
#print axioms resourceRRight
end PALogic.Spec.PA.Signed.Preproof
