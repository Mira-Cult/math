import NativeStaircaseLift
import NativeSemanticCompile
namespace NativeFiniteActorLD
open NativeLazyReceipt NativeLazyReceipt.Semantic
noncomputable section
open Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

/-- Only finite numerical labels for a finite set of actual actor
    observations. No global rank scale, ordinal or rank annotation. -/
def LocalStair {M : Carrier} (G : Good M) : Prop :=
  ∀ xs : List (Paired M),∃ label : Paired M→Nat,
    (∀ q∈xs,label q=0↔¬active q) ∧
    (∀ q∈xs,∀ s∈xs,label (act G q s)=stairMul (label q) (label s))

theorem localStairBase : LocalStair NativeLazyReceipt.Semantic.Polynomial.baseGood := by
  intro xs
  refine ⟨fun _=>0,?_,?_⟩
  · intro q _
    constructor
    · intro _ h
      rcases q with ⟨⟨a,b⟩,_⟩
      cases h
    · intro _;rfl
  · intro q hq s hs;rfl

def maxLabel {A : Type} (f : A→Nat) (xs : List A) : Nat := xs.foldr (fun a n=>max (f a) n) 0
theorem maxLabelBound {A : Type} (f : A→Nat) (xs : List A) (q : A) (h:q∈xs) : f q≤maxLabel f xs := by
  induction xs with
  | nil=>cases h
  | cons a xs ih=>
    simp only [maxLabel,List.foldr_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem localStairLift {M : Carrier} (G : Good M) (P : LocalStair G) (r : NTerm)
    (hi : ¬M (Marker r)) (hr : M r) : LocalStair (G.lift hi hr) := by
  intro xs
  obtain ⟨rank,T,A⟩:=P (xs.map (projPair r))
  let n:=maxLabel rank (xs.map (projPair r))
  let lab:=liftedRank r n rank
  have term (q : Paired (Lift M (Marker r))) (hq:q∈xs) : rank (projPair r q)=0↔¬active (projPair r q) :=
    T _ (List.mem_map.mpr ⟨q,hq,rfl⟩)
  have bnd (q : Paired (Lift M (Marker r))) (hq:q∈xs) : rank (projPair r q)≤n :=
    maxLabelBound rank _ _ (List.mem_map.mpr ⟨q,hq,rfl⟩)
  have prod (q s : Paired (Lift M (Marker r))) (hq:q∈xs) (hs:s∈xs) :
      rank (act G (projPair r q) (projPair r s))=stairMul (rank (projPair r q)) (rank (projPair r s)) :=
    A _ (List.mem_map.mpr ⟨q,hq,rfl⟩) _ (List.mem_map.mpr ⟨s,hs,rfl⟩)
  refine ⟨lab,?_,?_⟩
  · intro q hq
    unfold lab liftedRank
    split
    · rename_i e
      simp [activeSpecial G r q e]
    · rename_i e
      exact (term q hq).trans (not_congr (activeRegular r q e)).symm
  · intro q mq s ms
    by_cases hq:active q
    · have out:=outputRegular G r hi hr q s hq
      have ep:=projAct G r hi hr q s
      unfold lab liftedRank
      rw [ite_eq_right out,ep,prod q s mq ms]
      by_cases eq:actorRoot q.val=Marker r
      · have q0:=(term q mq).mpr (projSpecialInactive G r hi hr q eq)
        rw [q0,ite_eq_left eq]
        unfold stairMul
        simp
        by_cases es:actorRoot s.val=Marker r
        · have s0:=(term s ms).mpr (projSpecialInactive G r hi hr s es)
          simp [es,s0]
        · have b:=bnd s ms
          have lt:rank (projPair r s)<n+1:=by omega
          simp [es,lt]
      · rw [ite_eq_right eq]
        by_cases es:actorRoot s.val=Marker r
        · have s0:=(term s ms).mpr (projSpecialInactive G r hi hr s es)
          have b:=bnd q mq
          have qn:rank (projPair r q)≠0:=fun e=>(term q mq).mp e ((activeRegular r q eq).mp hq)
          have hlt:¬n+1<rank (projPair r q):=by omega
          simp [ite_eq_left es,s0,stairMul,qn,hlt]
        · rw [ite_eq_right es]
    · have qi:lab q=0:=by
        unfold lab liftedRank
        have ne:actorRoot q.val≠Marker r:=fun e=>hq (activeSpecial G r q e)
        rw [ite_eq_right ne]
        exact (term q mq).mpr (fun z=>hq ((activeRegular r q ne).mpr z))
      rw [inactiveAct (G.lift hi hr) q s hq,qi,stairMul]
      simp

theorem localStairUnion {M : Nat→Carrier} (C : GameChain M) (Gs : ∀n,Good (M n))
    (Ps : ∀ n,LocalStair (Gs n)) : LocalStair (Good.union_rank_free C Gs) := by
  let GU:=Good.union_rank_free C Gs
  let E : Chain M:=fun i=>(C i).1
  intro xs
  let terms := xs.flatMap fun q=>[actorRoot q.val,q.val.1,q.val.2]
  obtain ⟨n,hn⟩:=E.finite_cover terms
  have cover (q : Paired (Union M)) (hq:q∈xs) : M n q.val.1∧M n q.val.2 :=
    ⟨hn _ (List.mem_flatMap.mpr ⟨q,hq,by simp⟩) q.property.1,
      hn _ (List.mem_flatMap.mpr ⟨q,hq,by simp⟩) q.property.2⟩
  have acCover (q : Paired (Union M)) (hq:q∈xs) : active q→M n (actorRoot q.val) :=
    hn _ (List.mem_flatMap.mpr ⟨q,hq,by simp⟩)
  let stage (q : Paired (Union M)) : Paired (M n) :=
    if h:M n q.val.1∧M n q.val.2 then ⟨q.val,h⟩ else ⟨(.leaf,.leaf),(Gs n).leaf,(Gs n).leaf⟩
  have stEq (q : Paired (Union M)) (h:M n q.val.1∧M n q.val.2) :
      stage q=⟨q.val,h⟩:=by simp [stage,h]
  have acEq (q : Paired (Union M)) (hq:q∈xs) : active (stage q)↔active q := by
    rw [stEq q (cover q hq)]
    exact ⟨fun h=>⟨n,h⟩,acCover q hq⟩
  obtain ⟨rank,T,A⟩:=Ps n (xs.map stage)
  let label:=fun q=>rank (stage q)
  refine ⟨label,?_,?_⟩
  · intro q hq
    unfold label
    exact (T _ (List.mem_map.mpr ⟨q,hq,rfl⟩)).trans (not_congr (acEq q hq))
  · intro q hq s hs
    by_cases aq:active q
    · let p:=act GU q s
      let Q:=stage q
      let S:=stage s
      have qact:=acCover q hq aq
      have fx := F.from_direct_union E Gs (evalFCert GU q.val s.val.1 s.property.1).1 (cover q hq).1 (cover q hq).2 (cover s hs).1 (fun _=>qact)
      have fy := F.from_direct_union E Gs (evalFCert GU q.val s.val.2 s.property.2).1 (cover q hq).1 (cover q hq).2 (cover s hs).2 (fun _=>qact)
      have pm : M n p.val.1∧M n p.val.2:=⟨fx.member (cover s hs).1,fy.member (cover s hs).2⟩
      have eq : stage p=act (Gs n) Q S := by
        change stage p=act (Gs n) (stage q) (stage s)
        rw [stEq p pm,stEq q (cover q hq),stEq s (cover s hs)]
        apply Subtype.ext;apply Prod.ext
        · exact F.det fx (evalFCert (Gs n) q.val s.val.1 (cover s hs).1).1
        · exact F.det fy (evalFCert (Gs n) q.val s.val.2 (cover s hs).2).1
      change rank (stage p)=stairMul (rank Q) (rank S)
      rw [eq]
      exact A Q (List.mem_map.mpr ⟨q,hq,rfl⟩) S (List.mem_map.mpr ⟨s,hs,rfl⟩)
    · change label (act GU q s)=_
      rw [inactiveAct GU q s aq]
      have h:= (T (stage q) (List.mem_map.mpr ⟨q,hq,rfl⟩)).mpr (fun e=>aq ((acEq q hq).mp e))
      change label q=0 at h
      simp [h,stairMul]

#print axioms localStairBase
#print axioms localStairLift
#print axioms localStairUnion
end
end NativeFiniteActorLD
