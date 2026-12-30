import ArithmeticSemantics.Diagram.Model

/-! Soundness in a family of truth diagrams. Keep scope at each
*refuting* side, so neither cut nor the two eigenrules presuppose a
separate scope-preservation theorem for proof trees. -/
namespace Z3Source.Diagram

variable {k r : Nat} {c : Ctx} {s : SortTy} {a : Fm} {xs ys : Signed} {V W P : Fm → Prop}

def Yes (c : Ctx) (V : Fm → Prop) (a : Fm) := a.wf c = true ∧ V a
def No (c : Ctx) (V : Fm → Prop) (a : Fm) := a.wf c = true ∧ ¬ V a

theorem All.first (h : All P (a::xs)) : P a := h _ (by simp)
theorem All.rest (h : All P (a::xs)) : All P xs := fun _ e => h _ (List.mem_cons_of_mem _ e)

theorem All.reverseInsert {a : Fm} (h : insertAt? r a xs = some ys)
    (g : All P ys) : All P (a::xs) := by
  induction r generalizing xs ys with
  | zero => simp [insertAt?] at h; exact h.symm ▸ g
  | succ j ih =>
    cases xs with
    | nil => cases h
    | cons b xs =>
      cases e : insertAt? j a xs with
      | none => simp [insertAt?,e] at h
      | some zs =>
        simp only [insertAt?,e,Option.map_some,Option.some.injEq] at h
        subst ys
        have u := ih e g.rest
        exact All.cons u.first (All.cons g.first u.rest)

theorem All.agreeY (h : All (Yes c V) xs) (p : Agrees c s V W) :
    All (Yes (c.push s) W) (xs.map (Fm.lift s 0)) := by
  intro y u
  obtain ⟨x,e,rfl⟩ := List.mem_map.mp u
  exact ⟨lift_fm (h x e).1 _ _, (p x (h x e).1).mp (h x e).2⟩

theorem All.agreeN (h : All (No c V) xs) (p : Agrees c s V W) :
    All (No (c.push s) W) (xs.map (Fm.lift s 0)) := by
  intro y u
  obtain ⟨x,e,rfl⟩ := List.mem_map.mp u
  exact ⟨lift_fm (h x e).1 _ _, fun t => (h x e).2 ((p x (h x e).1).mpr t)⟩

def Audited (m : Model k) (c : Ctx) (q : Seq) :=
  ∀ V, m.state c V → All (Yes c V) q.ant → All (No c V) q.suc → False

theorem inputs (o : Option Seq) : o = none ∨ ∃ xs ys, o = some ⟨xs,ys⟩ := by
  cases o with
  | none => exact .inl rfl
  | some q => exact .inr ⟨_,_,rfl⟩

theorem needed {p : Prop} [Decidable p] {x : Option Seq} {y : Seq} :
    ((if p then x else none) = some y) ↔ (p ∧ x = some y) := by
  by_cases h : p <;> simp [h]

set_option maxHeartbeats 1500000 in
theorem audit (m : Model k) {p : Pf} {q : Seq} (e : infer c p = some q) :
    Audited m c q := by
  induction p generalizing c q with
  | id a =>
    simp only [infer,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact fun _ _ x y => y.first.2 x.first.2
  | botL =>
    simp only [infer,Option.some.injEq] at e
    subst q
    exact fun _ v x _ => (m.laws v).zero x.first.2
  | wkL a p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact fun V t x y => i h V t x.rest y
  | wkR a p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact fun V t x y => i h V t x y.rest
  | ctrL p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    rcases xs with _|⟨b,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    subst b
    exact fun V t x y => i h V t (All.cons x.first x) y
  | ctrR p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    rcases ys with _|⟨b,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    subst b
    exact fun V t x y => i h V t x (All.cons y.first y)
  | unfocusL r p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    simp only [infer,h] at e
    obtain ⟨w,f,rfl⟩ := Option.map_eq_some_iff.mp e
    exact fun V t x y => i h V t (All.reverseInsert f x) y
  | unfocusR r p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    simp only [infer,h] at e
    obtain ⟨w,f,rfl⟩ := Option.map_eq_some_iff.mp e
    exact fun V t x y => i h V t x (All.reverseInsert f y)
  | cut u p l i j =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases inputs (infer c l) with h2|⟨xs2,ys2,h2⟩
    · simp [infer,h2] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h,h2] at e
    rcases xs2 with _|⟨b,xs2⟩
    · simp [infer,h,h2] at e
    simp only [infer,h,h2,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
    obtain ⟨wf,g,rfl⟩ := e
    obtain ⟨⟨⟨ga,gb⟩,gu⟩,gv⟩ := g
    subst a b xs ys
    intro V t x y
    by_cases b : V u
    · exact j h2 V t (All.cons ⟨wf,b⟩ x) y
    · exact i h V t x (All.cons ⟨wf,b⟩ y)
  | negL p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,Option.some.injEq] at e
    subst q
    intro V t x y
    obtain ⟨wf,no⟩ := x.first
    exact i h V t x.rest (All.cons ⟨wf,((m.laws t).neg (x := a) wf).mp no⟩ y)
  | negR p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,Option.some.injEq] at e
    subst q
    intro V t x y
    obtain ⟨wf,no⟩ := y.first
    exact i h V t (All.cons ⟨wf,Classical.byContradiction
      (fun u => no (((m.laws t).neg (x := a) wf).mpr u))⟩ x) y.rest
  | impL p l i j =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases inputs (infer c l) with h2|⟨xs2,ys2,h2⟩
    · simp [infer,h2] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h,h2] at e
    rcases xs2 with _|⟨b,xs2⟩
    · simp [infer,h,h2] at e
    simp only [infer,h,h2,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    obtain ⟨gx,gy⟩ := g
    subst xs ys
    intro V t x y
    obtain ⟨wf,yes⟩ := x.first
    obtain ⟨fa,fb⟩ := Bool.and_eq_true _ _ |>.mp (show (a.wf c && b.wf c) = true from wf)
    have qa := Classical.byContradiction (p := V a) fun nn => i h V t x.rest (All.cons ⟨fa,nn⟩ y)
    exact j h2 V t (All.cons ⟨fb,((m.laws t).arr fa fb).mp yes qa⟩ x.rest) y
  | impR p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    rcases ys with _|⟨b,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,Option.some.injEq] at e
    subst q
    intro V t x y
    obtain ⟨wf,no⟩ := y.first
    obtain ⟨fa,fb⟩ := Bool.and_eq_true _ _ |>.mp (show (a.wf c && b.wf c) = true from wf)
    apply no
    apply ((m.laws t).arr fa fb).mpr
    intro va
    exact Classical.byContradiction fun nn => i h V t (All.cons ⟨fa,va⟩ x) (All.cons ⟨fb,nn⟩ y.rest)
  | andL1 b p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    intro V t x y
    obtain ⟨wf,z⟩ := x.first
    have wfA := ((Bool.and_eq_true _ _).mp (show (a.wf c && b.wf c) = true from wf)).1
    exact i h V t (All.cons ⟨wfA,(((m.laws t).conj wfA g).mp z).1⟩ x.rest) y
  | andL2 a p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨b,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    intro V t x y
    obtain ⟨wf,z⟩ := x.first
    have wfB := ((Bool.and_eq_true _ _).mp (show (a.wf c && b.wf c) = true from wf)).2
    exact i h V t (All.cons ⟨wfB,(((m.laws t).conj g wfB).mp z).2⟩ x.rest) y
  | andR p l i j =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases inputs (infer c l) with h2|⟨xs2,ys2,h2⟩
    · simp [infer,h2] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h,h2] at e
    rcases ys2 with _|⟨b,ys2⟩
    · simp [infer,h,h2] at e
    simp only [infer,h,h2,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    obtain ⟨gx,gy⟩ := g
    subst xs2 ys2
    intro V t x y
    obtain ⟨wf,no⟩ := y.first
    obtain ⟨fa,fb⟩ := Bool.and_eq_true _ _ |>.mp (show (a.wf c && b.wf c) = true from wf)
    apply no
    apply ((m.laws t).conj fa fb).mpr
    exact ⟨Classical.byContradiction fun nn => i h V t x (All.cons ⟨fa,nn⟩ y.rest),
      Classical.byContradiction fun nn => j h2 V t x (All.cons ⟨fb,nn⟩ y.rest)⟩
  | orL p l i j =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases inputs (infer c l) with h2|⟨xs2,ys2,h2⟩
    · simp [infer,h2] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h,h2] at e
    rcases xs2 with _|⟨b,xs2⟩
    · simp [infer,h,h2] at e
    simp only [infer,h,h2,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    obtain ⟨gx,gy⟩ := g
    subst xs2 ys2
    intro V t x y
    obtain ⟨wf,z⟩ := x.first
    obtain ⟨fa,fb⟩ := Bool.and_eq_true _ _ |>.mp (show (a.wf c && b.wf c) = true from wf)
    rcases ((m.laws t).disj fa fb).mp z with va|vb
    · exact i h V t (All.cons ⟨fa,va⟩ x.rest) y
    · exact j h2 V t (All.cons ⟨fb,vb⟩ x.rest) y
  | orR1 b p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    intro V t x y
    obtain ⟨wf,no⟩ := y.first
    have fa := ((Bool.and_eq_true _ _).mp (show (a.wf c && b.wf c) = true from wf)).1
    exact i h V t x (All.cons ⟨fa,fun v => no (((m.laws t).disj fa g).mpr (.inl v))⟩ y.rest)
  | orR2 a p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨b,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    intro V t x y
    obtain ⟨wf,no⟩ := y.first
    have fb := ((Bool.and_eq_true _ _).mp (show (a.wf c && b.wf c) = true from wf)).2
    exact i h V t x (All.cons ⟨fb,fun v => no (((m.laws t).disj g fb).mpr (.inr v))⟩ y.rest)
  | allL s z u p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,ga,rfl⟩ := e
    subst a
    obtain ⟨⟨f,d⟩,b⟩ := g
    intro V t x y
    exact i h V t (All.cons ⟨sub_fm d f b (Nat.zero_le _),
      (m.laws t).inst f d b x.first.2⟩ x.rest) y
  | exR s z u p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,ga,rfl⟩ := e
    subst a
    obtain ⟨⟨f,d⟩,b⟩ := g
    intro V t x y
    exact i h V t x (All.cons ⟨sub_fm d f b (Nat.zero_le _),
      fun z => y.first.2 ((m.laws t).pack f d b z)⟩ y.rest)
  | allR s z l p i =>
    rcases inputs (infer (c.push s) p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,ge,rfl⟩ := e
    rw [ge] at h
    obtain ⟨⟨f,d⟩,_⟩ := g
    intro V t x y
    obtain ⟨W,r,u,b⟩ := m.challenge t f d y.first.2
    exact i h W r (x.agreeY u) (All.cons ⟨d,b⟩ (y.rest.agreeN u))
  | exL s z l p i =>
    rcases inputs (infer (c.push s) p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,ge,rfl⟩ := e
    rw [ge] at h
    obtain ⟨⟨f,d⟩,_⟩ := g
    intro V t x y
    obtain ⟨W,r,u,b⟩ := m.witness t f d x.first.2
    exact i h W r (All.cons ⟨d,b⟩ (x.rest.agreeY u)) (y.agreeN u)
  | comp s x =>
    simp only [infer,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact fun _ t _ y => y.first.2 ((m.laws t).comp g.1 g.2)
  | ext s =>
    simp only [infer,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact fun _ t _ y => y.first.2 ((m.laws t).ext g)
  | ind x =>
    simp only [infer,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact fun _ t _ y => y.first.2 ((m.laws t).ind g.1 g.2)
  | eqRefl s u =>
    simp only [infer,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact fun _ t _ y => y.first.2 ((m.laws t).eqR g.1 g.2)
  | eqSubst s u w z =>
    simp only [infer,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact fun _ t x y => y.first.2 ((m.laws t).change g.1.1.1 g.1.1.2 g.1.2 g.2 x.first.2 x.rest.first.2)
  | pa a =>
    simp only [infer,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact fun _ t _ y => y.first.2 ((m.laws t).pa g a)

theorem sound (h : Fits c xs) (g : Fits c ys) (d : Der c xs ys) : Valid c xs ys := by
  obtain ⟨p,e⟩ := d
  intro m V t x y
  exact audit m e V t (fun a z => ⟨h a z,x a z⟩) (fun a z => ⟨g a z,y a z⟩)

theorem exactValid (h : Fits c xs) (g : Fits c ys) : Der c xs ys ↔ Valid c xs ys :=
  ⟨sound h g,complete h g⟩

#print axioms exactValid
end Z3Source.Diagram

