import NativeIntrinsicExtensionInitial
import NativeCompileLocalStair
namespace NativeFiniteActorLD
open NativeLazyReceipt NativeLazyReceipt.Semantic
open Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 100000
theorem unionClassExhaustion {M : Nat→Carrier} (C : GameChain M)
    (Gs : ∀ i,Good (M i)) (Ps : ∀ i,LocalStair (Gs i))
    (q : RankClass (Good.union_rank_free C Gs) (localStairUnion C Gs Ps)) :
    ∃ i,∃ p:RankClass (Gs i) (Ps i),
      classEmbedding (Gs i) (Ps i) (Good.union_rank_free C Gs) (localStairUnion C Gs Ps) (C.union_game Gs i) p=q := by
  obtain ⟨q,rfl⟩:=Quotient.exists_rep q
  by_cases a:active q
  · obtain ⟨i,hi⟩:=a
    let p : Paired (M i) := ⟨q.val,(Gs i).down _ _ hi⟩
    refine ⟨i,rankMk _ _ p,?_⟩
    change rankMk _ _ (classRepLift (Good.union_rank_free C Gs) (C.union_game Gs i).1 p)=rankMk _ _ q
    apply congrArg (rankMk _ _)
    apply Subtype.ext
    simp [classRepLift,show active p from hi,actorIncl,p]
  · let p:=terminalPair (Gs 0)
    refine ⟨0,rankMk _ _ p,?_⟩
    change rankMk _ _ (classRepLift (Good.union_rank_free C Gs) (C.union_game Gs 0).1 p)=rankMk _ _ q
    rw [classRepLift,ite_eq_right (terminalPairInactive (Gs 0))]
    exact (rankMkEq _ _ _ _).mpr ((sameRankInactive (Good.union_rank_free C Gs) (localStairUnion C Gs Ps) _ q a).mpr (terminalPairInactive (Good.union_rank_free C Gs)))
#print axioms unionClassExhaustion
end
end NativeFiniteActorLD
