import ArithmeticCalculus.Embedding

/-! One syntax-directed checked-source interpretation plan. The caller
sets its genuine semantic namespace and explicitly chooses a proof
(theorem) or data (def) result. There is no conversion between semantic
carriers and no new source checker.

The plan inspects the actual source Pf and infer equalities. All 29
branches retain the checker-generated child-inference, nonempty sequent,
equality and eigenvariable obligations. Recursive interpretations use
actual structural children, not guessed conclusions. The declared
result invokes the original semantics in its own namespace. The
executable data declaration retains its original structural recursive
body and equations; the proof-only declaration uses the same recursion
schema. No common operation keywords are registered in the parser. -/
open Lean in
set_option hygiene false in
macro "declare_guarded_source_derivation " mode:ident nm:ident : command => do
  let body ← `(term| by
    cases p with
    | id a =>
      simp only [infer,needed,Option.some.injEq] at e
      obtain ⟨g,rfl⟩ := e
      exact fun _ _ _ u v => Fact.app u.head v.head
    | botL =>
      simp only [infer,Option.some.injEq] at e
      subst q
      exact fun _ _ _ u _ => u.head
    | wkL a p =>
      rcases h : infer c p with _|⟨xs,ys⟩
      · simp [infer,h] at e
      simp only [infer,h,needed,Option.some.injEq] at e
      obtain ⟨g,rfl⟩ := e
      exact fun _ _ r u v => $nm (p:=p) hk len h _ _ r u.tail v
    | wkR a p =>
      rcases h : infer c p with _|⟨xs,ys⟩
      · simp [infer,h] at e
      simp only [infer,h,needed,Option.some.injEq] at e
      obtain ⟨g,rfl⟩ := e
      exact fun _ _ r u v => $nm (p:=p) hk len h _ _ r u v.tail
    | ctrL p =>
      rcases h : infer c p with _|⟨xs,ys⟩
      · simp [infer,h] at e
      rcases xs with _|⟨a,xs⟩
      · simp [infer,h] at e
      rcases xs with _|⟨b,xs⟩
      · simp [infer,h] at e
      simp only [infer,h,needed,Option.some.injEq] at e
      obtain ⟨g,rfl⟩ := e
      subst b
      exact fun _ _ r u v => $nm (p:=p) hk len h _ _ r (u.cons u.head) v
    | ctrR p =>
      rcases h : infer c p with _|⟨xs,ys⟩
      · simp [infer,h] at e
      rcases ys with _|⟨a,ys⟩
      · simp [infer,h] at e
      rcases ys with _|⟨b,ys⟩
      · simp [infer,h] at e
      simp only [infer,h,needed,Option.some.injEq] at e
      obtain ⟨g,rfl⟩ := e
      subst b
      exact fun _ _ r u v => $nm (p:=p) hk len h _ _ r u (v.cons v.head)
    | unfocusL r p =>
      rcases h : infer c p with _|⟨xs,ys⟩
      · simp [infer,h] at e
      rcases xs with _|⟨a,xs⟩
      · simp [infer,h] at e
      simp only [infer,h] at e
      rcases f : insertAt? r a xs with _|w
      · simp [f] at e
      simp only [f,Option.map_some,Option.some.injEq] at e
      subst q
      exact fun _ _ r u v => $nm (p:=p) hk len h _ _ r (fun _ m => u _ (insertSubs f m)) v
    | unfocusR r p =>
      rcases h : infer c p with _|⟨xs,ys⟩
      · simp [infer,h] at e
      rcases ys with _|⟨a,ys⟩
      · simp [infer,h] at e
      simp only [infer,h] at e
      rcases f : insertAt? r a ys with _|w
      · simp [f] at e
      simp only [f,Option.map_some,Option.some.injEq] at e
      subst q
      exact fun _ _ r u v => $nm (p:=p) hk len h _ _ r u (fun _ m => v _ (insertSubs f m))
    | cut u p l =>
      rcases h : infer c p with _|⟨xs,ys⟩
      · simp [infer,h] at e
      rcases h2 : infer c l with _|⟨xs2,ys2⟩
      · simp [infer,h2] at e
      rcases ys with _|⟨a,ys⟩
      · simp [infer,h,h2] at e
      rcases xs2 with _|⟨b,xs2⟩
      · simp [infer,h,h2] at e
      simp only [infer,h,h2,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
      obtain ⟨wf,g,rfl⟩ := e
      obtain ⟨⟨⟨ga,gb⟩,gu⟩,gv⟩ := g
      subst a b xs ys
      exact ($nm (p:=p) hk len h).cut ($nm (p:=l) hk len h2)
    | negL p =>
      rcases h : infer c p with _|⟨xs,ys⟩
      · simp [infer,h] at e
      rcases ys with _|⟨a,ys⟩
      · simp [infer,h] at e
      simp only [infer,h,Option.some.injEq] at e
      subst q
      exact fun _ _ r u v => $nm (p:=p) hk len h _ _ r u.tail (v.cons u.head)
    | negR p =>
      rcases h : infer c p with _|⟨xs,ys⟩
      · simp [infer,h] at e
      rcases xs with _|⟨a,xs⟩
      · simp [infer,h] at e
      simp only [infer,h,Option.some.injEq] at e
      subst q
      exact fun ρ _ r u v => $nm (p:=p) hk len h _ _ r (u.cons ((ev ρ a).build v.head)) v.tail
    | impL p l =>
      rcases h : infer c p with _|⟨xs,ys⟩
      · simp [infer,h] at e
      rcases h2 : infer c l with _|⟨xs2,ys2⟩
      · simp [infer,h2] at e
      rcases ys with _|⟨a,ys⟩
      · simp [infer,h,h2] at e
      rcases xs2 with _|⟨b,xs2⟩
      · simp [infer,h,h2] at e
      simp only [infer,h,h2,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
      obtain ⟨g,rfl⟩ := e
      obtain ⟨gx,gy⟩ := g
      subst xs ys
      exact ($nm (p:=p) hk len h).impL ($nm (p:=l) hk len h2)
    | impR p =>
      rcases h : infer c p with _|⟨xs,ys⟩
      · simp [infer,h] at e
      rcases xs with _|⟨a,xs⟩
      · simp [infer,h] at e
      rcases ys with _|⟨b,ys⟩
      · simp [infer,h] at e
      simp only [infer,h,Option.some.injEq] at e
      subst q
      exact ($nm (p:=p) hk len h).impR
    | andL1 b p =>
      rcases h : infer c p with _|⟨xs,ys⟩
      · simp [infer,h] at e
      rcases xs with _|⟨a,xs⟩
      · simp [infer,h] at e
      simp only [infer,h,needed,Option.some.injEq] at e
      obtain ⟨g,rfl⟩ := e
      exact fun _ _ r u v => $nm (p:=p) hk len h _ _ r (u.tail.cons u.head.1) v
    | andL2 a p =>
      rcases h : infer c p with _|⟨xs,ys⟩
      · simp [infer,h] at e
      rcases xs with _|⟨b,xs⟩
      · simp [infer,h] at e
      simp only [infer,h,needed,Option.some.injEq] at e
      obtain ⟨g,rfl⟩ := e
      exact fun _ _ r u v => $nm (p:=p) hk len h _ _ r (u.tail.cons u.head.2) v
    | andR p l =>
      rcases h : infer c p with _|⟨xs,ys⟩
      · simp [infer,h] at e
      rcases h2 : infer c l with _|⟨xs2,ys2⟩
      · simp [infer,h2] at e
      rcases ys with _|⟨a,ys⟩
      · simp [infer,h,h2] at e
      rcases ys2 with _|⟨b,ys2⟩
      · simp [infer,h,h2] at e
      simp only [infer,h,h2,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
      obtain ⟨g,rfl⟩ := e
      obtain ⟨gx,gy⟩ := g
      subst xs2 ys2
      exact ($nm (p:=p) hk len h).andR ($nm (p:=l) hk len h2)
    | orL p l =>
      rcases h : infer c p with _|⟨xs,ys⟩
      · simp [infer,h] at e
      rcases h2 : infer c l with _|⟨xs2,ys2⟩
      · simp [infer,h2] at e
      rcases xs with _|⟨a,xs⟩
      · simp [infer,h,h2] at e
      rcases xs2 with _|⟨b,xs2⟩
      · simp [infer,h,h2] at e
      simp only [infer,h,h2,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
      obtain ⟨g,rfl⟩ := e
      obtain ⟨gx,gy⟩ := g
      subst xs2 ys2
      exact ($nm (p:=p) hk len h).orL ($nm (p:=l) hk len h2)
    | orR1 b p =>
      rcases h : infer c p with _|⟨xs,ys⟩
      · simp [infer,h] at e
      rcases ys with _|⟨a,ys⟩
      · simp [infer,h] at e
      simp only [infer,h,needed,Option.some.injEq] at e
      obtain ⟨g,rfl⟩ := e
      exact ($nm (p:=p) hk len h).orR1
    | orR2 a p =>
      rcases h : infer c p with _|⟨xs,ys⟩
      · simp [infer,h] at e
      rcases ys with _|⟨b,ys⟩
      · simp [infer,h] at e
      simp only [infer,h,needed,Option.some.injEq] at e
      obtain ⟨g,rfl⟩ := e
      exact ($nm (p:=p) hk len h).orR2
    | allL s z u p =>
      rcases h : infer c p with _|⟨xs,ys⟩
      · simp [infer,h] at e
      rcases xs with _|⟨a,xs⟩
      · simp [infer,h] at e
      simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
      obtain ⟨g,ga,rfl⟩ := e
      subst a
      exact Valid.allL hk g.2 ($nm (p:=p) hk len h)
    | exR s z u p =>
      rcases h : infer c p with _|⟨xs,ys⟩
      · simp [infer,h] at e
      rcases ys with _|⟨a,ys⟩
      · simp [infer,h] at e
      simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
      obtain ⟨g,ga,rfl⟩ := e
      subst a
      exact Valid.exR hk g.2 ($nm (p:=p) hk len h)
    | allR s z l p =>
      rcases h : infer (c.push s) p with _|⟨xs,ys⟩
      · simp [infer,h] at e
      simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
      obtain ⟨g,ge,rfl⟩ := e
      rw [ge] at h
      exact Valid.allR hk ($nm (p:=p) hk (by rw [Ctx.push_length,len]) h)
    | exL s z l p =>
      rcases h : infer (c.push s) p with _|⟨xs,ys⟩
      · simp [infer,h] at e
      simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
      obtain ⟨g,ge,rfl⟩ := e
      rw [ge] at h
      exact Valid.exL hk ($nm (p:=p) hk (by rw [Ctx.push_length,len]) h)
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
  )
  if mode.getId.toString == "proof" then
    `(command|
theorem $nm {k : Nat} {c : Ctx} (hk : 1 < k) (len : c.length = k)
    {p : Pf} {q : Seq} (e : infer c p = some q) : Valid k c q :=
  $body
termination_by structural p

)
  else if mode.getId.toString == "data" then
    `(command|
def $nm {k : Nat} {c : Ctx} (hk : 1 < k) (len : c.length = k)
    {p : Pf} {q : Seq} (e : infer c p = some q) : Valid k c q :=
  $body
termination_by structural p

)
  else Macro.throwError "expected proof or data declaration mode"
