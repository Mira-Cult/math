import ApertureDiagramEigen

/-! The truth conditions of maximal consistent diagrams. -/
namespace Z3Source.Diagram
variable {c : Ctx} {s t : SortTy} {x y a : Fm} {u v : Tm}
namespace World
variable (w : World c)

theorem denial (h : x.wf c = true) (n : ¬ w.yes x) : w.no x :=
  (w.total x h).resolve_left n

theorem theoremOf (h : x.wf c = true) (d : Der c [] [x]) : w.yes x := by
  apply Classical.byContradiction
  intro n
  exact w.ok .nil (.cons (w.denial h n) .nil) d

theorem zero : ¬ w.yes .bot := fun h =>
  w.ok (.cons h .nil) .nil ⟨.botL,rfl⟩

theorem neg (h : x.wf c = true) : w.yes (.neg x) ↔ ¬w.yes x := by
  constructor
  · intro p q
    exact w.ok (.cons p (.cons q .nil)) .nil ⟨.negL (.id x),by simp [infer,h,SeqOf]⟩
  · intro n
    apply Classical.byContradiction
    intro m
    exact w.ok .nil (.cons (w.denial (x := .neg x) h m) (.cons (w.denial h n) .nil))
      ⟨.negR (.id x),by simp [infer,h,SeqOf]⟩

theorem conj (h : x.wf c = true) (g : y.wf c = true) :
    w.yes (.and x y) ↔ w.yes x ∧ w.yes y := by
  constructor
  · intro p
    constructor
    · apply Classical.byContradiction
      intro n
      exact w.ok (.cons p .nil) (.cons (w.denial h n) .nil)
        ⟨.andL1 y (.id x),by simp [infer,h,g,SeqOf]⟩
    · apply Classical.byContradiction
      intro n
      exact w.ok (.cons p .nil) (.cons (w.denial g n) .nil)
        ⟨.andL2 x (.id y),by simp [infer,h,g,SeqOf]⟩
  · rintro ⟨p,q⟩
    apply Classical.byContradiction
    intro m
    exact w.ok (.cons p (.cons q .nil))
      (.cons (w.denial (x := .and x y) (by simp [Fm.wf,h,g]) m) .nil)
      ⟨.andR (.unfocusL 1 (.wkL y (.id x))) (.wkL x (.id y)),
        by simp [infer,h,g,SeqOf,insertAt?]⟩

theorem disj (h : x.wf c = true) (g : y.wf c = true) :
    w.yes (.or x y) ↔ w.yes x ∨ w.yes y := by
  constructor
  · intro p
    apply Classical.byContradiction
    intro n
    exact w.ok (.cons p .nil)
      (.cons (w.denial h (not_or.mp n).1) (.cons (w.denial g (not_or.mp n).2) .nil))
      ⟨.orL (.unfocusR 1 (.wkR y (.id x))) (.wkR x (.id y)),
        by simp [infer,h,g,SeqOf,insertAt?]⟩
  · intro p
    apply Classical.byContradiction
    intro n
    have m := w.denial (x := .or x y) (by simp [Fm.wf,h,g]) n
    rcases p with p|q
    · exact w.ok (.cons p .nil) (.cons m .nil) ⟨.orR1 y (.id x),by simp [infer,h,g,SeqOf]⟩
    · exact w.ok (.cons q .nil) (.cons m .nil) ⟨.orR2 x (.id y),by simp [infer,h,g,SeqOf]⟩

theorem arr (h : x.wf c = true) (g : y.wf c = true) :
    w.yes (.imp x y) ↔ (w.yes x → w.yes y) := by
  constructor
  · intro p q
    apply Classical.byContradiction
    intro n
    exact w.ok (.cons p (.cons q .nil)) (.cons (w.denial g n) .nil)
      ⟨.impL (.unfocusR 1 (.wkR y (.id x))) (.unfocusL 1 (.wkL x (.id y))),
        by simp [infer,h,g,SeqOf,insertAt?]⟩
  · intro f
    apply Classical.byContradiction
    intro n
    have m := w.denial (x := .imp x y) (by simp [Fm.wf,h,g]) n
    rcases w.total x h with p|q
    · exact w.ok (.cons (f p) .nil) (.cons m .nil)
        ⟨.impR (.wkL x (.id y)),by simp [infer,h,g,SeqOf]⟩
    · exact w.ok .nil (.cons m (.cons q .nil))
        ⟨.impR (.wkR y (.id x)),by simp [infer,h,g,SeqOf]⟩

theorem inst (f : w.yes (.all s x)) (e : u.has c s = true) :
    w.yes (x.subst s 0 u) := by
  have h := w.yw _ f
  simp only [Fm.wf,Bool.and_eq_true] at h
  have r := sub_fm h.2 h.1 e (Nat.zero_le _)
  apply Classical.byContradiction
  intro n
  exact w.ok (.cons f .nil) (.cons (w.denial r n) .nil)
    ⟨.allL s x u (.id (x.subst s 0 u)),by simp [infer,e,h.1,h.2,r,SeqOf]⟩

theorem pack (ok : c.allows s = true) (b : x.wf (c.push s) = true)
    (e : u.has c s = true) (f : w.yes (x.subst s 0 u)) : w.yes (.ex s x) := by
  apply Classical.byContradiction
  intro n
  exact w.ok (.cons f .nil) (.cons (w.denial (by simp [Fm.wf,ok,b]) n) .nil)
    ⟨.exR s x u (.id (x.subst s 0 u)),by simp [infer,e,ok,b,w.yw _ f,SeqOf]⟩

theorem eqR (ok : c.allows s = true) (e : u.has c s = true) : w.yes (.eq s u u) :=
  w.theoremOf (by simp [Fm.wf,ok,e]) ⟨.eqRefl s u,by simp [infer,SeqOf,ok,e]⟩

theorem change (p : w.yes (.eq s u v)) (b : x.wf (c.push s) = true)
    (f : w.yes (x.subst s 0 u)) : w.yes (x.subst s 0 v) := by
  have g := w.yw _ p
  simp only [Fm.wf,Bool.and_eq_true] at g
  apply Classical.byContradiction
  intro n
  exact w.ok (.cons p (.cons f .nil))
    (.cons (w.denial (sub_fm b g.1.1 g.2 (Nat.zero_le _)) n) .nil)
    ⟨.eqSubst s u v x,by simp [infer,SeqOf,g.1.1,g.1.2,g.2,b]⟩

end World
end Z3Source.Diagram
