import NativeFiniteActorLiftMaps
namespace NativeFiniteActorLD
open NativeLazyReceipt NativeLazyReceipt.Semantic
noncomputable section
open Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 100000
def stairMul (a b : Nat) : Nat := if a=0 ∨ b<a then b else 0
structure Staircase {M : Carrier} (G : Good M) (n : Nat) (rank : Paired M→Nat) : Prop where
  bound : ∀ q,rank q≤n
  terminal : ∀ q,rank q=0 ↔ ¬active q
  product : ∀ q s,rank (act G q s)=stairMul (rank q) (rank s)
  cover : ∀ k≤n,∃ q,rank q=k

def specialPair {M : Carrier} (G : Good M) (r : NTerm) (hi : ¬ M (Marker r)) (hr : M r) :
    Paired (Lift M (Marker r)) :=
  ⟨(r,.leaf),old_member_lift G.down hi hr,old_member_lift G.down hi G.leaf⟩

def liftedRank {M : Carrier} (r : NTerm) (n : Nat) (rank : Paired M→Nat) (q : Paired (Lift M (Marker r))) : Nat :=
  if actorRoot q.val=Marker r then n+1 else rank (projPair r q)

theorem projSpecialInactive {M : Carrier} (G : Good M) (r : NTerm) (hi : ¬M (Marker r)) (hr : M r) (q : Paired (Lift M (Marker r))) (e : actorRoot q.val=Marker r) : ¬active (projPair r q) := by
  rcases q with ⟨⟨a,b⟩,ha,hb⟩
  change NTerm.pair a b=NTerm.pair r .leaf at e
  obtain ⟨ea,eb⟩:=NTerm.pair.inj e
  subst a;subst b
  change ¬ M (.pair (project (Marker r) r) (project (Marker r) .leaf))
  rw [project_old G.down hi hr,project_old G.down hi G.leaf];exact hi

theorem activeRegular {M : Carrier} (r : NTerm) (q : Paired (Lift M (Marker r))) (e : actorRoot q.val≠Marker r) :
    active q ↔ active (projPair r q) := by
  unfold active Lift actorRoot projPair
  exact iff_of_eq (congrArg M (project_pair_ne e))

theorem activeSpecial {M : Carrier} (G : Good M) (r : NTerm) (q : Paired (Lift M (Marker r))) (e : actorRoot q.val=Marker r) : active q := by
  unfold active
  rw [e];exact special_member G.leaf

theorem outputRegular {M : Carrier} (G : Good M) (r : NTerm) (hi : ¬ M (Marker r)) (hr : M r) (q s : Paired (Lift M (Marker r))) (hq : active q) :
    actorRoot (act (G.lift hi hr) q s).val≠Marker r :=
  Step.target_regular r ((stepIffAct (G.lift hi hr) q (act (G.lift hi hr) q s)).mpr ⟨hq,s,rfl⟩)

theorem sectRegular {M : Carrier} (r : NTerm) (q : Paired M) : actorRoot (sectPair r q).val≠Marker r := by
  intro e
  have h : sectionMap (Marker r) q.val.2=.leaf := (NTerm.pair.inj e).2
  cases hq:q.val.2 <;> simp [hq,sectionMap,Marker] at h

theorem liftedStaircase {M : Carrier} (G : Good M) (r : NTerm) (hi : ¬M (Marker r)) (hr : M r)
    {n : Nat} {rank : Paired M→Nat} (S : Staircase G n rank) :
    Staircase (G.lift hi hr) (n+1) (liftedRank r n rank) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro q
    unfold liftedRank
    split
    · omega
    · have h:=S.bound (projPair r q);omega
  · intro q
    unfold liftedRank
    split
    · rename_i e
      simp [activeSpecial G r q e]
    · rename_i e
      exact (S.terminal _).trans (not_congr (activeRegular r q e)).symm
  · intro q s
    by_cases hq : active q
    · have out := outputRegular G r hi hr q s hq
      have ep := projAct G r hi hr q s
      unfold liftedRank
      rw [ite_eq_right out,ep,S.product]
      by_cases eq : actorRoot q.val=Marker r
      · have q0 := (S.terminal _).mpr (projSpecialInactive G r hi hr q eq)
        rw [q0,ite_eq_left eq]
        unfold stairMul
        simp
        by_cases es : actorRoot s.val=Marker r
        · have s0 := (S.terminal _).mpr (projSpecialInactive G r hi hr s es)
          simp [es,s0]
        · have b:=S.bound (projPair r s)
          have lt:rank (projPair r s)<n+1:=by omega
          simp [es,lt]
      · rw [ite_eq_right eq]
        by_cases es : actorRoot s.val=Marker r
        · have s0 := (S.terminal _).mpr (projSpecialInactive G r hi hr s es)
          have b:=S.bound (projPair r q)
          have h0 : rank (projPair r q)≠0 := fun e => (S.terminal _).mp e ((activeRegular r q eq).mp hq)
          have hlt : ¬n+1<rank (projPair r q):=by omega
          simp [ite_eq_left es,s0,stairMul,h0,hlt]
        · rw [ite_eq_right es]
    · have qi : liftedRank r n rank q=0 := by
        unfold liftedRank
        have neq : actorRoot q.val≠Marker r:=fun e=>hq (activeSpecial G r q e)
        rw [ite_eq_right neq]
        exact (S.terminal _).mpr (fun z=>hq ((activeRegular r q neq).mpr z))
      rw [inactiveAct (G.lift hi hr) q s hq,qi,stairMul]
      simp
  · intro k hk
    by_cases e:k=n+1
    · subst k
      exact ⟨specialPair G r hi hr,by simp [liftedRank,specialPair,actorRoot,Marker]⟩
    · obtain ⟨q,hq⟩:=S.cover k (by omega)
      refine ⟨sectPair r q,?_⟩
      rw [liftedRank,ite_eq_right (sectRegular r q),projSectPair,hq]
#print axioms liftedStaircase
end
end NativeFiniteActorLD
