import NativeFiniteActorLD
namespace NativeFiniteActorLD
open NativeLazyReceipt NativeLazyReceipt.Semantic
noncomputable section
open Classical
set_option maxRecDepth 100000
set_option maxHeartbeats 500000

abbrev Label (M : Carrier) := {t : NTerm // M t}

def label {M : Carrier} (G : Good M) (q : Paired M) : Label M :=
  if h : active q then ⟨actorRoot q.val,h⟩ else ⟨.leaf,G.leaf⟩

theorem rootInjective (q s : Actor) (h : actorRoot q=actorRoot s) : q=s := by
  simp only [actorRoot,NTerm.pair.injEq] at h
  exact Prod.ext h.1 h.2

theorem labelEquiv {M : Carrier} (G : Good M) (q s : Paired M) : label G q=label G s↔equiv q s := by
  constructor
  · intro e
    by_cases hq:active q <;> by_cases hs:active s
    · unfold label at e
      rw [dite_eq_left hq,dite_eq_left hs] at e
      exact Or.inl (Subtype.ext (rootInjective _ _ (congrArg Subtype.val e)))
    · unfold label at e
      rw [dite_eq_left hq,dite_eq_right hs] at e
      have e':actorRoot q.val=NTerm.leaf:=congrArg Subtype.val e
      exact False.elim (by cases q.val; cases e')
    · unfold label at e
      rw [dite_eq_right hq,dite_eq_left hs] at e
      have e':NTerm.leaf=actorRoot s.val:=congrArg Subtype.val e
      exact False.elim (by cases s.val; cases e')
    · exact Or.inr ⟨hq,hs⟩
  · rintro (rfl|⟨hq,hs⟩)
    · rfl
    · unfold label
      rw [dite_eq_right hq,dite_eq_right hs]

def labelQ {M : Carrier} (G : Good M) : ActorQuotient M→Label M :=
  Quotient.lift (label G) (fun q s h=>(labelEquiv G q s).mpr h)

theorem labelQInjective {M : Carrier} (G : Good M) : Function.Injective (labelQ G) := by
  intro q s
  refine Quotient.inductionOn q ?_
  intro q
  refine Quotient.inductionOn s ?_
  intro s h
  exact Quotient.sound ((labelEquiv G q s).mp h)

/-- A Good native chart always has an inactive actor with admitted
    children. Otherwise iterating the actual leaf response gives an
    infinite descent in the existing actor order. -/
theorem inactiveExists {M : Carrier} (G : Good M) : ∃ q : Paired M,¬active q := by
  by_cases no : ∃ q : Paired M,¬active q
  · exact no
  exfalso
  have all (q : Paired M) : active q := by
    by_cases h:active q
    · exact h
    · exact False.elim (no ⟨q,h⟩)
  have impossible (q : Actor) : M q.1→M q.2→False := by
    induction q using G.wf.induction with
    | h q ih=>
      intro ha hb
      have act:M (actorRoot q):=all ⟨q,ha,hb⟩
      exact ih (actorRoot q,actorRoot q) ⟨act,.leaf,.leaf,G.leaf,G.leaf,.leaf act,.leaf act⟩ act act
  exact impossible (.leaf,.leaf) G.leaf G.leaf

theorem labelQSurjective {M : Carrier} (G : Good M) : Function.Surjective (labelQ G) := by
  intro t
  rcases t with ⟨t,ht⟩
  cases t with
  | leaf=>
    obtain ⟨q,hq⟩:=inactiveExists G
    refine ⟨Quotient.mk _ q,?_⟩
    change label G q=⟨NTerm.leaf,ht⟩
    unfold label;rw [dite_eq_right hq]
  | pair a b=>
    obtain ⟨ha,hb⟩:=G.down a b ht
    let q : Paired M:=⟨(a,b),ha,hb⟩
    refine ⟨Quotient.mk _ q,?_⟩
    change label G q=⟨NTerm.pair a b,ht⟩
    unfold label
    rw [dite_eq_left (show active q from ht)]
    rfl

theorem labelIso {M : Carrier} (G : Good M) : Function.Injective (labelQ G) ∧ Function.Surjective (labelQ G) :=
  ⟨labelQInjective G,labelQSurjective G⟩

def top {M : Carrier} (G : Good M) : ActorQuotient M := Quotient.mk _ (Classical.choose (inactiveExists G))

theorem topLeft {M : Carrier} (G : Good M) (q : ActorQuotient M) : mul G (top G) q=q := by
  refine Quotient.inductionOn q ?_
  intro q
  change Quotient.mk _ (act G (Classical.choose (inactiveExists G)) q)=Quotient.mk _ q
  rw [inactiveAct G _ _ (Classical.choose_spec (inactiveExists G))]

theorem topRight {M : Carrier} (G : Good M) (q : ActorQuotient M) : mul G q (top G)=top G := by
  refine Quotient.inductionOn q ?_
  intro q
  let s:=Classical.choose (inactiveExists G)
  have hs:=Classical.choose_spec (inactiveExists G)
  change Quotient.mk _ (act G q s)=Quotient.mk _ s
  exact Quotient.sound (Or.inr ⟨reflectAct G q s hs,hs⟩)

#print axioms labelIso
#print axioms topLeft
#print axioms topRight
end
end NativeFiniteActorLD
