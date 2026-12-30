import FiniteOrderAnalysis.Internal.ApertureDiagramDefinitions

/-! Induction, comprehension and equality substitution for formula-
defined predicates. The index ranges over *all* natural terms. -/
namespace Aperture.Names
open Bridge Formula Z3Source Z3Source.Diagram
variable {k : Nat} {M : Henkin k} {P : NumTm → Prop} {u v : NumTm}

abbrev Unary (M : Henkin k) (P : NumTm → Prop) :=
  Defined M 1 (fun xs => P (xs 0))

theorem unaryBody (a : Unary M P) :
    ∃ x : Fm, Shape k x ∧ ∀ i, M.truth (fill 0 i x) ↔ P i := by
  obtain ⟨x,e,s⟩ := a
  refine ⟨x,e,fun i => ?_⟩
  have t := s (terms i Fin.elim0)
  rw [envOpen,env,Assign.up_embed,Ren.id_up,Assign.fm_embed,Ren.id_fm] at t
  exact t

theorem unroll (t : NumTm) (x : Fm) :
    fill 0 t x.substSucc = fill 0 t.succ x := by
  have w : Assign.comp (Assign.comp (Assign.pick 0 (.num t))
      (Assign.pick 0 (.num (.succ (.var 0))))) (Assign.bump .nat 1) =
      Assign.pick 0 (.num t.succ) := by
    apply Assign.ext
    · intro i
      cases i <;> simp [Assign.comp,Assign.pick,Assign.bump,Assign.embed,Ren.bump,
        Assign.num,NumTm.subst]
    · intro s i
      simp [Assign.comp,Assign.pick,Assign.bump,Assign.embed,Ren.bump]
  unfold fill Fm.substSucc
  rw [←Assign.fm_pick (show (Tm.num t).ty = .nat from rfl),
    ←Assign.fm_pick (show (Tm.num t.succ).ty = .nat from rfl),
    ←Assign.fm_pick (show (Tm.num (.succ (.var 0))).ty = .nat from rfl),
    ←Assign.fm_bump,←Assign.fm_comp,←Assign.fm_comp,w]

theorem underBody (g : 2 ≤ k) {x : Fm} (s : Shape k x) :
    ∃ c : Ctx, c.length = k ∧ c.allows .real = true ∧ x.wf (c.push .nat) = true := by
  have w : Shape k (.all .nat x) := ⟨Nat.lt_of_lt_of_le (by decide : 0 < 2) g,s⟩
  obtain ⟨c,l,t⟩ := w.ready
  simp only [Fm.wf,Bool.and_eq_true] at t
  exact ⟨c,l,decide_eq_true (show SortTy.real.level < c.length from l ▸ g),t.2⟩

theorem inductionOnTerms (g : 2 ≤ k) (a : Unary M P) (b : P .zero)
    (s : ∀ x, P x → P x.succ) : ∀ x, P x := by
  obtain ⟨x,h,ok⟩ := unaryBody a
  obtain ⟨c,l,e,w⟩ := underBody g h
  have nat := below e
  have r : Says M (indFormula x) (P .zero → (∀ i, P i → P i.succ) → ∀ i, P i) := by
    apply Says.arr
    · exact fun _ => ok .zero
    apply Says.arr
    · apply Says.everyN
      intro i
      apply Says.arr
      · exact fun _ => ok i
      · change Says M (fill 0 i x.substSucc) (P i.succ)
        rw [unroll]
        exact fun _ => ok _
    · exact Says.everyN fun i _ => ok i
  exact (r ⟨c,l,indFits nat w⟩).mp ((M.laws l).ind nat w) b s

theorem replaceTerm (g : 2 ≤ k) (a : Unary M P) (e : Equal M u v) (h : P u) : P v := by
  obtain ⟨x,d,r⟩ := unaryBody a
  have b : SortTy.nat.level < k := Nat.lt_of_lt_of_le (by decide : 0 < 2) g
  have s : Shape k (.and (.eqN u v) (.all .nat x)) := ⟨⟨b,rfl,rfl⟩,b,d⟩
  obtain ⟨c,l,w⟩ := s.ready
  simp only [Fm.wf,Fm.eqN,Bool.and_eq_true] at w
  exact (r v).mp ((M.laws l).change w.2.1 w.1.1.2 w.1.2 w.2.2 e ((r u).mpr h))

theorem named (g : 2 ≤ k) (a : Unary M P) :
    ∃ G : Nat, ∀ t, M.truth (.memN t G) ↔ P t := by
  obtain ⟨x,d,r⟩ := unaryBody a
  obtain ⟨c,l,e,w⟩ := underBody g d
  have ok := specFits e w
  obtain ⟨u,b,v⟩ := (M.existsLaw l e ok).mp ((M.laws l).comp e w)
  cases u with
  | num => cases b
  | setVar t i =>
    cases show t = .nat from SortTy.set.inj b
    have ty : (Tm.setVar .nat i).ty = SortTy.real := rfl
    have read : assign 0 i (specFormula .nat x) = .all .nat (.iff (.memN (.var 0) i) x) := by
      change (specFormula .nat x).subst .real 0 (.setVar .nat i) = _
      simp only [specFormula,Fm.iff,Fm.subst]
      have cancel : Fm.subst .real 0 (.setVar .nat i) (x.lift .real 0) = x :=
        Assign.cancel ty x
      change Fm.all .nat (.iff (.memN (.var 0) i)
        (Fm.subst .real 0 (.setVar .nat i) (x.lift .real 0))) = _
      rw [cancel]; rfl
    have ready := opened l e ok ty
    change M.truth (assign 0 i _) at v
    change Ready k (assign 0 i _) at ready
    rw [read] at v ready
    have z : Says M (.all .nat (.iff (.memN (.var 0) i) x))
        (∀ t, (M.truth (.memN t i) → P t) ∧ (P t → M.truth (.memN t i))) := by
      apply Says.everyN
      intro t
      have ht : Says M (fill 0 t x) (P t) := fun _ => r t
      exact Says.conj (Says.arr (Says.same (.memN t i)) ht) (Says.arr ht (Says.same (.memN t i)))
    have h := (z ready).mp v
    exact ⟨i,fun t => ⟨(h t).1,(h t).2⟩⟩

end Aperture.Names

