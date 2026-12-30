import NativeIntrinsicStairRelation
import NativeSemanticRank
import NativeRankFaithfulProductMap
namespace NativeFiniteActorLD
open NativeLazyReceipt NativeLazyReceipt.Semantic
noncomputable section
open Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 100000

def rankSetoid {M : Carrier} (G : Good M) (P : LocalStair G) : Setoid (Paired M) where
  r:=sameRank G
  iseqv:=⟨sameRankRefl G P,sameRankSymm G,sameRankTrans G P⟩

abbrev RankClass {M : Carrier} (G : Good M) (P : LocalStair G) := Quotient (rankSetoid G P)
def rankMk {M : Carrier} (G : Good M) (P : LocalStair G) (q : Paired M) : RankClass G P := Quotient.mk _ q

def classZero {M : Carrier} (G : Good M) (P : LocalStair G) : RankClass G P := rankMk G P (Classical.choose (inactiveExists G))

def classMul {M : Carrier} (G : Good M) (P : LocalStair G) (q s : RankClass G P) : RankClass G P :=
  Quotient.liftOn₂ q s (fun q s=>rankMk G P (act G q s))
    (fun _ _ _ _ h k=>Quotient.sound (sameRankCongr G P h k))

def classLt {M : Carrier} (G : Good M) (P : LocalStair G) (q s : RankClass G P) : Prop :=
  Quotient.liftOn₂ q s (lowerRank G)
    (fun _ _ _ _ h k=>propext (lowerRankCongr G P h k))

theorem rankMkEq {M : Carrier} (G : Good M) (P : LocalStair G) (q s : Paired M) :
    rankMk G P q=rankMk G P s↔sameRank G q s :=
  ⟨fun h=>Quotient.exact h,fun h=>Quotient.sound h⟩

theorem rankMkZero {M : Carrier} (G : Good M) (P : LocalStair G) (q : Paired M) :
    rankMk G P q=classZero G P↔¬active q :=
  (rankMkEq G P q _).trans (sameRankInactive G P q _ (Classical.choose_spec (inactiveExists G)))

theorem classLTTrans {M : Carrier} (G : Good M) (P : LocalStair G) (a b c : RankClass G P)
    (ab : classLt G P a b) (bc : classLt G P b c) : classLt G P a c := by
  revert bc;revert ab
  refine Quotient.inductionOn a ?_
  intro a
  refine Quotient.inductionOn b ?_
  intro b
  refine Quotient.inductionOn c ?_
  intro c ab bc
  exact lowerRankTrans G P ab bc

theorem classLTIrrefl {M : Carrier} (G : Good M) (P : LocalStair G) (a : RankClass G P) :
    ¬classLt G P a a := by
  refine Quotient.inductionOn a ?_
  intro a
  exact lowerRankIrrefl G P a

theorem classLTTri {M : Carrier} (G : Good M) (P : LocalStair G) (a b : RankClass G P) :
    classLt G P a b∨a=b∨classLt G P b a := by
  refine Quotient.inductionOn a ?_
  intro a
  refine Quotient.inductionOn b ?_
  intro b
  exact (lowerRankTri G P a b).elim Or.inl
    (fun h=>h.elim (fun e=>Or.inr (Or.inl (Quotient.sound e))) (fun e=>Or.inr (Or.inr e)))

theorem classLTZero {M : Carrier} (G : Good M) (P : LocalStair G) (q : RankClass G P) :
    ¬classLt G P q (classZero G P) := by
  refine Quotient.inductionOn q ?_
  intro q h
  exact (Classical.choose_spec (inactiveExists G)) h.1

theorem classZeroLower {M : Carrier} (G : Good M) (P : LocalStair G) (q : RankClass G P) :
    q≠classZero G P→classLt G P (classZero G P) q := by
  refine Quotient.inductionOn q ?_
  intro q h
  exact ⟨Classical.byContradiction (fun e=>h ((rankMkZero G P q).mpr e)),Or.inl (Classical.choose_spec (inactiveExists G))⟩

theorem classWF {M : Carrier} (G : Good M) (P : LocalStair G) : WellFounded (classLt G P) := by
  have ac : ∀ q : Paired M,Acc (classLt G P) (rankMk G P q) := by
    intro q
    induction q using (InvImage.wf (fun q : Paired M=>q.val) G.wf).induction with
    | h q ih=>
      apply Acc.intro
      intro c lt
      obtain ⟨p,rfl⟩:=Quotient.exists_rep c
      change lowerRank G p q at lt
      let ch:=act G q p
      have eq : rankMk G P ch=rankMk G P p:=Quotient.sound (lowerRankSelect G P lt)
      have st : Step M ch.val q.val:=(stepIffAct G q ch).mpr ⟨lt.1,p,rfl⟩
      have h := ih ch st
      rw [eq] at h
      exact h
  exact WellFounded.intro (fun q=>by
    obtain ⟨p,rfl⟩:=Quotient.exists_rep q
    exact ac p)

def intrinsicScale {M : Carrier} (G : Good M) (P : LocalStair G) : Scale (RankClass G P) where
  lt:=classLt G P
  wf:=classWF G P
  zero:=classZero G P
  trans:=classLTTrans G P _ _ _
  trichotomy:=classLTTri G P
  zero_min:=classLTZero G P

theorem classProductExact {M : Carrier} (G : Good M) (P : LocalStair G) (q s : RankClass G P) :
    classMul G P q s=if q=classZero G P∨classLt G P s q then s else classZero G P := by
  refine Quotient.inductionOn q ?_
  intro q
  refine Quotient.inductionOn s ?_
  intro s
  by_cases hq:active q
  · have qne : rankMk G P q≠classZero G P:=fun e=>(rankMkZero G P q).mp e hq
    by_cases lt:lowerRank G s q
    · change rankMk G P (act G q s)=(if rankMk G P q=classZero G P∨lowerRank G s q then rankMk G P s else classZero G P)
      rw [ite_eq_left (Or.inr lt)]
      exact Quotient.sound (lowerRankSelect G P lt)
    · change rankMk G P (act G q s)=(if rankMk G P q=classZero G P∨lowerRank G s q then rankMk G P s else classZero G P)
      rw [ite_eq_right (fun h=>h.elim qne lt)]
      exact (rankMkZero G P _).mpr (fun a=>lt ⟨hq,Or.inr a⟩)
  · change rankMk G P (act G q s)=(if rankMk G P q=classZero G P∨lowerRank G s q then rankMk G P s else classZero G P)
    rw [inactiveAct G q s hq,ite_eq_left (Or.inl ((rankMkZero G P q).mpr hq))]

/-- Map from the original actor quotient (inactive observers only
    identified) to the canonical algebraic rank quotient. -/
def classMap {M : Carrier} (G : Good M) (P : LocalStair G) : ActorQuotient M→RankClass G P :=
  Quotient.lift (rankMk G P) (fun _q _s h=>by
    rcases h with rfl|⟨hq,hs⟩
    · rfl
    · exact ((rankMkZero G P _).mpr hq).trans ((rankMkZero G P _).mpr hs).symm)

theorem classMapSurj {M : Carrier} (G : Good M) (P : LocalStair G) : Function.Surjective (classMap G P) := by
  intro q
  obtain ⟨p,rfl⟩:=Quotient.exists_rep q
  exact ⟨Quotient.mk _ p,rfl⟩

theorem classMapHom {M : Carrier} (G : Good M) (P : LocalStair G) (q s : ActorQuotient M) :
    classMap G P (mul G q s)=classMul G P (classMap G P q) (classMap G P s) := by
  refine Quotient.inductionOn q ?_
  intro q
  refine Quotient.inductionOn s ?_
  intro s
  rfl

theorem classMapStop {M : Carrier} (G : Good M) (P : LocalStair G) (q : ActorQuotient M) :
    classMap G P q=classZero G P↔q=top G := by
  refine Quotient.inductionOn q ?_
  intro q
  change rankMk G P q=classZero G P↔Quotient.mk _ q=Quotient.mk _ (Classical.choose (inactiveExists G))
  rw [rankMkZero]
  constructor
  · intro h
    exact Quotient.sound (Or.inr ⟨h,Classical.choose_spec (inactiveExists G)⟩)
  · intro h
    rcases Quotient.exact h with e|⟨h,_⟩
    · subst q
      exact Classical.choose_spec (inactiveExists G)
    · exact h

theorem classMapCovers {M : Carrier} (G : Good M) (P : LocalStair G) (T : Aperture.Tree Nat)
    (q : ActorQuotient M) :
    NativeRankFaithfulProductMap.Covers (mul G) (top G) q T↔
    NativeRankFaithfulProductMap.Covers (classMul G P) (classZero G P) (classMap G P q) T :=
  NativeRankFaithfulProductMap.productMapCovers (mul G) (classMul G P) (top G) (classZero G P) (classMap G P)
    (classMapSurj G P) (classMapHom G P) (classMapStop G P) T q

#print axioms intrinsicScale
#print axioms classProductExact
#print axioms classMapCovers
end
end NativeFiniteActorLD
