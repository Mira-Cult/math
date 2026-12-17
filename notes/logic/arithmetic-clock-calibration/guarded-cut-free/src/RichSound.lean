import RichValid
/-! Soundness for the actual Z3Source checker. Case decomposition follows
the stock scope proof in ApertureOpenWf. The semantic actions are new. -/
namespace RichGentzen
open Z3Source
open Z3Source.OpenWf
variable {k : Nat} {c : Ctx}

theorem valid (hk : 1 < k) (len : c.length = k) {p : Pf} {q : Seq}
    (e : infer c p = some q) : Valid k c q := by
  induction p generalizing c q with
  | id a =>
    simp only [infer,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact fun _ _ _ u v => Fact.app u.head v.head
  | botL =>
    simp only [infer,Option.some.injEq] at e
    subst q
    exact fun _ _ _ u _ => u.head
  | wkL a p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact fun _ _ r u v => i len h _ _ r u.tail v
  | wkR a p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact fun _ _ r u v => i len h _ _ r u v.tail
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
    exact fun _ _ r u v => i len h _ _ r (u.cons u.head) v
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
    exact fun _ _ r u v => i len h _ _ r u (v.cons v.head)
  | unfocusL r p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    simp only [infer,h] at e
    obtain ⟨w,f,rfl⟩ := Option.map_eq_some_iff.mp e
    exact fun _ _ r u v => i len h _ _ r (fun _ m => u _ (insertSubs f m)) v
  | unfocusR r p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    simp only [infer,h] at e
    obtain ⟨w,f,rfl⟩ := Option.map_eq_some_iff.mp e
    exact fun _ _ r u v => i len h _ _ r u (fun _ m => v _ (insertSubs f m))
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
    exact (i len h).cut (j len h2)
  | negL p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,Option.some.injEq] at e
    subst q
    exact fun _ _ r u v => i len h _ _ r u.tail (v.cons u.head)
  | negR p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,Option.some.injEq] at e
    subst q
    exact fun ρ _ r u v => i len h _ _ r (u.cons ((ev ρ a).build v.head)) v.tail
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
    exact (i len h).impL (j len h2)
  | impR p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    rcases ys with _|⟨b,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,Option.some.injEq] at e
    subst q
    exact (i len h).impR
  | andL1 b p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact fun _ _ r u v => i len h _ _ r (u.tail.cons u.head.1) v
  | andL2 a p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨b,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact fun _ _ r u v => i len h _ _ r (u.tail.cons u.head.2) v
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
    exact (i len h).andR (j len h2)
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
    exact (i len h).orL (j len h2)
  | orR1 b p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact (i len h).orR1
  | orR2 a p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨b,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact (i len h).orR2
  | allL s z u p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,ga,rfl⟩ := e
    subst a
    exact Valid.allL hk g.2 (i len h)
  | exR s z u p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,ga,rfl⟩ := e
    subst a
    exact Valid.exR hk g.2 (i len h)
  | allR s z l p i =>
    rcases inputs (infer (c.push s) p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,ge,rfl⟩ := e
    rw [ge] at h
    exact Valid.allR hk (i (by rw [Ctx.push_length,len]) h)
  | exL s z l p i =>
    rcases inputs (infer (c.push s) p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,ge,rfl⟩ := e
    rw [ge] at h
    exact Valid.exL hk (i (by rw [Ctx.push_length,len]) h)
  | comp s x =>
    simp only [infer,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact fun _ _ r _ v => Fact.app (r.comp hk len g.1 g.2) v.head
  | ext s =>
    simp only [infer,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact fun _ _ _ _ v => Fact.app (extensional _ s _) v.head
  | ind x =>
    simp only [infer,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact fun _ _ r _ v => Fact.app (r.ind hk len g.1 g.2) v.head
  | eqRefl s u =>
    simp only [infer,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact fun _ _ r _ v => Fact.app (r.obj hk g.2) v.head
  | eqSubst s u w z =>
    simp only [infer,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact Valid.replace hk g.1.1.2 g.1.2 g.2
  | pa a =>
    simp only [infer,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact fun _ _ _ _ v => Fact.app (arithmetic _ hk a _) v.head

#print axioms valid
end RichGentzen
