import NativeIntrinsicAllMoveRank
import NativeOmegaStaircaseWitness
namespace NativeFiniteActorLD
open NativeLazyReceipt NativeLazyReceipt.Semantic
open Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 100000
theorem simulationCovers {M N : Carrier} {R : Actor→Actor→Prop} (S : Simulation M N R)
    (T : Aperture.Tree Nat) : ∀ q p,R p q→(AlgebraTreeCovers M q T↔AlgebraTreeCovers N p T) := by
  induction T with
  | leaf=>intro q p r;exact Iff.rfl
  | node f ih=>
    intro q p r
    constructor
    · intro h i
      obtain ⟨s,st,c⟩:=h i
      obtain ⟨u,ut,ru⟩:=S.backward r st
      exact ⟨u,ut,(ih i s u ru).mp c⟩
    · intro h i
      obtain ⟨u,ut,c⟩:=h i
      obtain ⟨s,st,rs⟩:=S.forward r ut
      exact ⟨s,st,(ih i s u rs).mpr c⟩
def actorIncl {M N : Carrier} (E : Extension M N) (q : Paired M) : Paired N :=
  ⟨q.val,E.incl _ q.property.1,E.incl _ q.property.2⟩
def terminalPair {M : Carrier} (G : Good M) : Paired M := Classical.choose (inactiveExists G)
theorem terminalPairInactive {M : Carrier} (G : Good M) : ¬active (terminalPair G) :=
  Classical.choose_spec (inactiveExists G)
def classRepLift {M N : Carrier} (H : Good N) (E : Extension M N) (q : Paired M) : Paired N :=
  if active q then actorIncl E q else terminalPair H
theorem inactiveCovers {M N : Carrier} {q : Paired M} {p : Paired N}
    (hq : ¬active q) (hp : ¬active p) (T : Aperture.Tree Nat) :
    AlgebraTreeCovers M q.val T↔AlgebraTreeCovers N p.val T := by
  cases T with
  | leaf=>exact Iff.rfl
  | node f=>
    constructor
    · intro h;exact False.elim (hq (h 0).choose_spec.1.1)
    · intro h;exact False.elim (hp (h 0).choose_spec.1.1)
theorem classRepLiftCovers {M N : Carrier} (H : Good N) (E : GameExtension M N)
    (q : Paired M) (T : Aperture.Tree Nat) :
    AlgebraTreeCovers M q.val T↔AlgebraTreeCovers N (classRepLift H E.1 q).val T := by
  unfold classRepLift
  by_cases h:active q
  · rw [ite_eq_left h]
    obtain ⟨R,S⟩:=E.2
    exact simulationCovers S T _ _ (S.identity q.val h)
  · rw [ite_eq_right h]
    exact inactiveCovers h (terminalPairInactive H) T
theorem classRepSame {M : Carrier} (G : Good M) (P : LocalStair G) (q s : Paired M) :
    sameRank G q s↔∀ T,AlgebraTreeCovers M q.val T↔AlgebraTreeCovers M s.val T := by
  have h:=classEqIffAllCovers G P (Quotient.mk _ q) (Quotient.mk _ s)
  constructor
  · intro e T
    exact (quotientCovers G T q).trans (((h.mp (Quotient.sound e)) T).trans (quotientCovers G T s).symm)
  · intro h
    apply (rankMkEq G P q s).mp
    apply (classEqIffAllCovers G P (Quotient.mk _ q) (Quotient.mk _ s)).mpr
    intro T;exact (quotientCovers G T q).symm.trans ((h T).trans (quotientCovers G T s))
theorem classRepLower {M : Carrier} (G : Good M) (P : LocalStair G) (q s : Paired M) :
    lowerRank G q s↔
    (∀ T,AlgebraTreeCovers M q.val T→AlgebraTreeCovers M s.val T)∧
    ∃ T,AlgebraTreeCovers M s.val T∧¬AlgebraTreeCovers M q.val T := by
  have h:=classLtIffCoverProper G P (Quotient.mk _ q) (Quotient.mk _ s)
  constructor
  · intro lt
    obtain ⟨inc,T,cs,nq⟩:=h.mp lt
    exact ⟨fun T c=>(quotientCovers G T s).mpr (inc T ((quotientCovers G T q).mp c)),
      ⟨T,(quotientCovers G T s).mpr cs,fun c=>nq ((quotientCovers G T q).mp c)⟩⟩
  · rintro ⟨inc,T,cs,nq⟩
    exact h.mpr ⟨fun T c=>(quotientCovers G T s).mp (inc T ((quotientCovers G T q).mpr c)),
      ⟨T,(quotientCovers G T s).mp cs,fun c=>nq ((quotientCovers G T q).mpr c)⟩⟩
def classEmbedding {M N : Carrier} (G : Good M) (P : LocalStair G)
    (H : Good N) (Q : LocalStair H) (E : GameExtension M N) :
    RankClass G P→RankClass H Q :=
  Quotient.lift (fun q=>rankMk H Q (classRepLift H E.1 q)) (fun q s e=>by
    apply Quotient.sound
    apply (classRepSame H Q _ _).mpr
    intro T
    exact (classRepLiftCovers H E q T).symm.trans (((classRepSame G P q s).mp e T).trans (classRepLiftCovers H E s T)))
theorem classEmbeddingLt {M N : Carrier} (G : Good M) (P : LocalStair G)
    (H : Good N) (Q : LocalStair H) (E : GameExtension M N) (a b : RankClass G P) :
    classLt H Q (classEmbedding G P H Q E a) (classEmbedding G P H Q E b)↔classLt G P a b := by
  refine Quotient.inductionOn a ?_
  intro q;refine Quotient.inductionOn b ?_
  intro s
  change lowerRank H (classRepLift H E.1 q) (classRepLift H E.1 s)↔lowerRank G q s
  rw [classRepLower H Q,classRepLower G P]
  constructor
  · rintro ⟨inc,T,cs,nq⟩
    exact ⟨fun T c=>(classRepLiftCovers H E s T).mpr (inc T ((classRepLiftCovers H E q T).mp c)),
      ⟨T,(classRepLiftCovers H E s T).mpr cs,fun c=>nq ((classRepLiftCovers H E q T).mp c)⟩⟩
  · rintro ⟨inc,T,cs,nq⟩
    exact ⟨fun T c=>(classRepLiftCovers H E s T).mp (inc T ((classRepLiftCovers H E q T).mpr c)),
      ⟨T,(classRepLiftCovers H E s T).mp cs,fun c=>nq ((classRepLiftCovers H E q T).mpr c)⟩⟩
#print axioms classEmbeddingLt
end
end NativeFiniteActorLD
