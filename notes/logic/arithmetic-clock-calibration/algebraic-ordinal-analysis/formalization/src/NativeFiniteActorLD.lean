import NativeSemanticSafeLift
namespace NativeFiniteActorLD
open NativeLazyReceipt NativeLazyReceipt.Semantic
set_option maxRecDepth 100000
set_option maxHeartbeats 500000
noncomputable section
open Classical

/-- Actual paired actors on a Good native carrier. This definition
    uses no rank labels and has two genuine native input coordinates. -/
abbrev Paired (M : Carrier) := {q : Actor // M q.1 ∧ M q.2}

def evalF {M : Carrier} (G : Good M) (q : Actor) (t : NTerm) (ht : M t) : NTerm :=
  Classical.choose (F.total G.down G.wf q t ht)

theorem evalFCert {M : Carrier} (G : Good M) (q : Actor) (t : NTerm) (ht : M t) :
    F M q.1 q.2 t (evalF G q t ht) ∧ M (evalF G q t ht) :=
  Classical.choose_spec (F.total G.down G.wf q t ht)

def act {M : Carrier} (G : Good M) (q s : Paired M) : Paired M :=
  ⟨(evalF G q.val s.val.1 s.property.1,evalF G q.val s.val.2 s.property.2),
   (evalFCert G q.val s.val.1 s.property.1).2,(evalFCert G q.val s.val.2 s.property.2).2⟩

theorem actLD {M : Carrier} (G : Good M) (q s t : Paired M) :
    act G q (act G s t)=act G (act G q s) (act G q t) := by
  apply Subtype.ext
  apply Prod.ext
  · exact (F.det (evalFCert G q.val (act G s t).val.1 (act G s t).property.1).1
      (G.ld q.property.1 q.property.2 s.property.1 s.property.2 t.property.1
        (evalFCert G q.val s.val.1 s.property.1).1 (evalFCert G q.val s.val.2 s.property.2).1
        (evalFCert G s.val t.val.1 t.property.1).1 (evalFCert G q.val t.val.1 t.property.1).1
        (evalFCert G (act G q s).val (act G q t).val.1 (act G q t).property.1).1))
  · exact (F.det (evalFCert G q.val (act G s t).val.2 (act G s t).property.2).1
      (G.ld q.property.1 q.property.2 s.property.1 s.property.2 t.property.2
        (evalFCert G q.val s.val.1 s.property.1).1 (evalFCert G q.val s.val.2 s.property.2).1
        (evalFCert G s.val t.val.2 t.property.2).1 (evalFCert G q.val t.val.2 t.property.2).1
        (evalFCert G (act G q s).val (act G q t).val.2 (act G q t).property.2).1))

def active {M : Carrier} (q : Paired M) : Prop := M (actorRoot q.val)

theorem inactiveAct {M : Carrier} (G : Good M) (q s : Paired M) (h : ¬active q) : act G q s=s := by
  apply Subtype.ext; apply Prod.ext
  · exact F.det (evalFCert G q.val s.val.1 s.property.1).1 (.inactive h)
  · exact F.det (evalFCert G q.val s.val.2 s.property.2).1 (.inactive h)

theorem reflectAct {M : Carrier} (G : Good M) (q s : Paired M) (h : ¬active s) : ¬active (act G q s) :=
  G.reflect q.property.1 q.property.2 s.property.1 s.property.2
    (evalFCert G q.val s.val.1 s.property.1).1 (evalFCert G q.val s.val.2 s.property.2).1 h

/-- Exactly the observable identity actors are merged. Active actors
    remain distinct, because their action on the native leaf is their root. -/
def equiv {M : Carrier} (q s : Paired M) : Prop := q=s∨(¬active q∧¬active s)

theorem activeObservable {M : Carrier} (G : Good M) (q : Paired M) (h : active q) :
    evalF G q.val .leaf G.leaf=actorRoot q.val := F.det (evalFCert G q.val .leaf G.leaf).1 (.leaf h)

theorem actionKernel {M : Carrier} (G : Good M) (q s : Paired M) :
    equiv q s ↔ ∀t (ht : M t),evalF G q.val t ht=evalF G s.val t ht := by
  constructor
  · rintro (rfl|⟨hq,hs⟩) t ht
    · rfl
    · exact F.det (evalFCert G q.val t ht).1 (.inactive hq) |>.trans
        (F.det (evalFCert G s.val t ht).1 (.inactive hs)).symm
  · intro h
    by_cases hq:active q <;> by_cases hs:active s
    · have e:=h .leaf G.leaf
      rw [activeObservable G q hq,activeObservable G s hs] at e
      apply Or.inl
      apply Subtype.ext
      simp only [actorRoot,NTerm.pair.injEq] at e
      exact Prod.ext e.1 e.2
    · have e:=h .leaf G.leaf
      rw [activeObservable G q hq,F.det (evalFCert G s.val .leaf G.leaf).1 (.inactive hs)] at e
      exact False.elim (by cases q.val; cases e)
    · have e:=h .leaf G.leaf
      rw [F.det (evalFCert G q.val .leaf G.leaf).1 (.inactive hq),activeObservable G s hs] at e
      exact False.elim (by cases s.val; cases e)
    · exact Or.inr ⟨hq,hs⟩

def actorSetoid (M : Carrier) : Setoid (Paired M) where
  r:=equiv
  iseqv:=⟨fun _=>Or.inl rfl,fun h=>h.elim (fun e=>Or.inl e.symm) (fun e=>Or.inr e.symm),
    fun h k=>by rcases h with rfl|h;exact k;rcases k with rfl|k;exact Or.inr h;exact Or.inr ⟨h.1,k.2⟩⟩

theorem equivCongr {M : Carrier} (G : Good M) {q q' s s' : Paired M}
    (hq : equiv q q') (hs : equiv s s') : equiv (act G q s) (act G q' s') := by
  rcases hq with rfl|⟨hq,hq'⟩
  · rcases hs with rfl|⟨hs,hs'⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨reflectAct G _ _ hs,reflectAct G _ _ hs'⟩
  · rw [inactiveAct G q s hq,inactiveAct G q' s' hq']
    exact hs

abbrev ActorQuotient (M : Carrier) := Quotient (actorSetoid M)

def mul {M : Carrier} (G : Good M) (q s : ActorQuotient M) : ActorQuotient M :=
  Quotient.liftOn₂ q s (fun q s=>Quotient.mk (actorSetoid M) (act G q s))
    (fun _ _ _ _ h k=>Quotient.sound (equivCongr G h k))

theorem mulLD {M : Carrier} (G : Good M) (q s t : ActorQuotient M) :
    mul G q (mul G s t)=mul G (mul G q s) (mul G q t) := by
  refine Quotient.inductionOn q ?_
  intro q
  refine Quotient.inductionOn s ?_
  intro s
  refine Quotient.inductionOn t ?_
  intro t
  change Quotient.mk _ (act G q (act G s t))=Quotient.mk _ (act G (act G q s) (act G q t))
  rw [actLD G]

/-- All actual active paid branches occur as products. Conversely
    each product of an active actor with an admitted argument pair
    is exactly one original effective actor step. -/
theorem stepIffAct {M : Carrier} (G : Good M) (q p : Paired M) :
    Step M p.val q.val ↔ active q∧∃ s : Paired M,p=act G q s := by
  constructor
  · rintro ⟨h,x,y,hx,hy,fx,fy⟩
    refine ⟨h,⟨⟨(x,y),hx,hy⟩,?_⟩⟩
    apply Subtype.ext;apply Prod.ext
    · exact F.det fx (evalFCert G q.val x hx).1
    · exact F.det fy (evalFCert G q.val y hy).1
  · rintro ⟨h,s,rfl⟩
    exact ⟨h,s.val.1,s.val.2,s.property.1,s.property.2,(evalFCert G q.val s.val.1 s.property.1).1,(evalFCert G q.val s.val.2 s.property.2).1⟩

#print axioms mulLD
#print axioms equivCongr
#print axioms stepIffAct
end
end NativeFiniteActorLD
