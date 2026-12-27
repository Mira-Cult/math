import NativeIntrinsicExtensionInitial
import NativeCompileGreatestClass
namespace NativeFiniteActorLD
open NativeLazyReceipt NativeLazyReceipt.Semantic
open Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 100000
theorem regularLiftSim {M : Carrier} (G : Good M) (r : NTerm)
    (hi : ¬M (Marker r)) (hr:M r) :
    Simulation M (Lift M (Marker r)) (fun p q=>actorRoot p≠Marker r ∧ actorProject (Marker r) p=q) := by
  refine ⟨?_,?_,?_⟩
  · intro q h
    have hxy:=G.down q.1 q.2 h
    exact ⟨fun e=>hi (e▸h),Prod.ext (project_old G.down hi hxy.1) (project_old G.down hi hxy.2)⟩
  · intro p q o h step
    have st:=Step.project_regular G hi hr h.1 step
    rw [h.2] at st
    exact ⟨_,st,Step.target_regular r step,rfl⟩
  · intro q o s h st
    rw [←h.2] at st
    obtain ⟨p,hp,eq⟩:=Step.lift_regular G hi hr q s h.1 st
    exact ⟨p,hp,Step.target_regular r hp,eq⟩
theorem liftClassRegular {M : Carrier} (G : Good M) (P : LocalStair G)
    (r : NTerm) (hi : ¬M (Marker r)) (hr:M r)
    (q : Paired (Lift M (Marker r))) (reg : actorRoot q.val≠Marker r) :
    classEmbedding G P (G.lift hi hr) (localStairLift G P r hi hr)
      (GameExtension.safe_lift G hi hr) (rankMk G P (projPair r q))=
    rankMk (G.lift hi hr) (localStairLift G P r hi hr) q := by
  apply (rankMkEq (G.lift hi hr) (localStairLift G P r hi hr) _ _).mpr
  apply (classRepSame (G.lift hi hr) (localStairLift G P r hi hr) _ _).mpr
  intro T
  exact (classRepLiftCovers (G.lift hi hr) (GameExtension.safe_lift G hi hr) (projPair r q) T).symm.trans
    (simulationCovers (regularLiftSim G r hi hr) T _ _ ⟨reg,rfl⟩)
theorem liftClassExhaustion {M : Carrier} (G : Good M) (P : LocalStair G)
    (r : NTerm) (hi : ¬M (Marker r)) (hr:M r)
    (q : RankClass (G.lift hi hr) (localStairLift G P r hi hr)) :
    q=rankMk (G.lift hi hr) (localStairLift G P r hi hr) (specialPair G r hi hr)∨
      ∃ p,classEmbedding G P (G.lift hi hr) (localStairLift G P r hi hr)
        (GameExtension.safe_lift G hi hr) p=q := by
  obtain ⟨z,rfl⟩:=Quotient.exists_rep q
  by_cases h:actorRoot z.val=Marker r
  · left
    apply congrArg (rankMk _ _)
    apply Subtype.ext
    rcases z with ⟨⟨a,b⟩,ha,hb⟩
    change NTerm.pair a b=NTerm.pair r .leaf at h
    exact Prod.ext (NTerm.pair.inj h).1 (NTerm.pair.inj h).2
  · exact Or.inr ⟨rankMk G P (projPair r z),liftClassRegular G P r hi hr z h⟩
theorem liftClassStrict {M : Carrier} (G : Good M) (P : LocalStair G)
    (r : NTerm) (hi : ¬M (Marker r)) (hr:M r)
    (p : RankClass G P) :
    classLt (G.lift hi hr) (localStairLift G P r hi hr)
      (classEmbedding G P (G.lift hi hr) (localStairLift G P r hi hr) (GameExtension.safe_lift G hi hr) p)
      (rankMk (G.lift hi hr) (localStairLift G P r hi hr) (specialPair G r hi hr)) := by
  obtain ⟨q,rfl⟩:=Quotient.exists_rep p
  change lowerRank (G.lift hi hr) (classRepLift (G.lift hi hr) (GameExtension.safe_lift G hi hr).1 q) (specialPair G r hi hr)
  apply specialStrictGreatest
  intro eq
  by_cases h:active q
  · have e : actorRoot q.val=Marker r := by
      have es:=congrArg (fun p : Paired (Lift M (Marker r))=>actorRoot p.val) eq
      simpa [classRepLift,h,actorIncl,actorRoot,specialPair,Marker] using es
    exact hi (e▸h)
  · have es : terminalPair (G.lift hi hr)=specialPair G r hi hr := by simpa [classRepLift,h] using eq
    exact terminalPairInactive (G.lift hi hr) (es.symm▸special_member G.leaf)
#print axioms liftClassExhaustion
#print axioms liftClassStrict
end
end NativeFiniteActorLD
