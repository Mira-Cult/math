import NativeIntrinsicLiftClass
import NativeIntrinsicUnionClass
namespace NativeFiniteActorLD
open NativeLazyReceipt NativeLazyReceipt.Semantic
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
structure InitialEmbedding {A B : Type} (R : A→A→Prop) (S : B→B→Prop) (f : A→B) : Prop where
  injective : Function.Injective f
  order : ∀ a b,S (f a) (f b)↔R a b
  initial : ∀ a b,S b (f a)→∃ c,f c=b
theorem gameClassInitial {M N : Carrier} (G : Good M) (P : LocalStair G)
    (H : Good N) (Q : LocalStair H) (E : GameExtension M N) :
    InitialEmbedding (classLt G P) (classLt H Q) (classEmbedding G P H Q E) :=
  ⟨classEmbeddingInj G P H Q E,classEmbeddingLt G P H Q E,classEmbeddingInitial G P H Q E⟩

theorem liftClassSuccessor {M : Carrier} (G : Good M) (P : LocalStair G)
    (r : NTerm) (hi : ¬M (Marker r)) (hr:M r) :
    let H:=G.lift hi hr
    let Q:=localStairLift G P r hi hr
    let f:=classEmbedding G P H Q (GameExtension.safe_lift G hi hr)
    let z:=rankMk H Q (specialPair G r hi hr)
    InitialEmbedding (classLt G P) (classLt H Q) f ∧
      (∀ x,classLt H Q (f x) z) ∧ (∀ y,y=z∨∃ x,f x=y) :=
  ⟨gameClassInitial G P _ _ _,liftClassStrict G P r hi hr,liftClassExhaustion G P r hi hr⟩

theorem unionClassSup {M : Nat→Carrier} (C : GameChain M)
    (Gs : ∀ i,Good (M i)) (Ps : ∀ i,LocalStair (Gs i)) :
    let H:=Good.union_rank_free C Gs
    let Q:=localStairUnion C Gs Ps
    let f:=fun i=>classEmbedding (Gs i) (Ps i) H Q (C.union_game Gs i)
    (∀ i,InitialEmbedding (classLt (Gs i) (Ps i)) (classLt H Q) (f i)) ∧
      (∀ y,∃ i,∃ p,f i p=y) :=
  ⟨fun i=>gameClassInitial (Gs i) (Ps i) _ _ _,unionClassExhaustion C Gs Ps⟩
#print axioms gameClassInitial
#print axioms liftClassSuccessor
#print axioms unionClassSup
end
end NativeFiniteActorLD
