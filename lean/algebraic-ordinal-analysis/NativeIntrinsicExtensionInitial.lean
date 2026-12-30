import NativeIntrinsicExtension
namespace NativeFiniteActorLD
open NativeLazyReceipt NativeLazyReceipt.Semantic
open Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 100000
theorem classEmbeddingInj {M N : Carrier} (G : Good M) (P : LocalStair G)
    (H : Good N) (Q : LocalStair H) (E : GameExtension M N) :
    Function.Injective (classEmbedding G P H Q E) := by
  intro a b eq
  rcases classLTTri G P a b with lt|e|lt
  · have h:=(classEmbeddingLt G P H Q E a b).mpr lt
    rw [eq] at h
    exact False.elim (classLTIrrefl H Q _ h)
  · exact e
  · have h:=(classEmbeddingLt G P H Q E b a).mpr lt
    rw [eq] at h
    exact False.elim (classLTIrrefl H Q _ h)
theorem classEmbeddingInitial {M N : Carrier} (G : Good M) (P : LocalStair G)
    (H : Good N) (Q : LocalStair H) (E : GameExtension M N)
    (a : RankClass G P) (b : RankClass H Q)
    (lt : classLt H Q b (classEmbedding G P H Q E a)) :
    ∃ c,classEmbedding G P H Q E c=b := by
  obtain ⟨q,rfl⟩:=Quotient.exists_rep a
  obtain ⟨p,rfl⟩:=Quotient.exists_rep b
  change lowerRank H p (classRepLift H E.1 q) at lt
  have qa:active q := by
    apply Classical.byContradiction
    intro h
    have e:classRepLift H E.1 q=terminalPair H := by simp [classRepLift,h]
    exact terminalPairInactive H (e▸lt.1)
  have eq:classRepLift H E.1 q=actorIncl E.1 q := by simp [classRepLift,qa]
  rw [eq] at lt
  let z := act H (actorIncl E.1 q) p
  have zz:sameRank H z p:=lowerRankSelect H Q lt
  have st : Step N z.val q.val := (stepIffAct H (actorIncl E.1 q) z).mpr ⟨lt.1,p,rfl⟩
  obtain ⟨R,S⟩:=E.2
  obtain ⟨s,ss,rs⟩:=S.forward (S.identity q.val qa) st
  obtain ⟨ha,x,y,hx,hy,fx,fy⟩:=ss
  let u : Paired M:=⟨s,fx.member hx,fy.member hy⟩
  refine ⟨rankMk G P u,?_⟩
  change rankMk H Q (classRepLift H E.1 u)=rankMk H Q p
  apply Quotient.sound
  apply (classRepSame H Q _ _).mpr
  intro T
  exact (classRepLiftCovers H E u T).symm.trans ((simulationCovers S T _ _ rs).trans ((classRepSame H Q z p).mp zz T))
#print axioms classEmbeddingInj
#print axioms classEmbeddingInitial
end
end NativeFiniteActorLD
