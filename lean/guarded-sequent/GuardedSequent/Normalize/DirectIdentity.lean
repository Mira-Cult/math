import GuardedSequent.Normalize.DirectEquation
/-! Neutral witnesses on either side expand into a finite cut-free
derivation. The quantifier case freshens against the actual output
context; a quantified instance may use an arbitrary admissible name. -/
namespace RichGentzen.Direct
open Signed
variable {k s : Nat} {C D : Br} {a b t : E} {X Y : F k}

structure Bracket (a : E) (X : F k) : Prop where
  positive : ∀ {C}, pos a ∈ C → X.P C (.hyp a)
  negative : ∀ {C}, neg a ∈ C → X.N C (.hyp a)

namespace Bracket

theorem bot (k : Nat) : Bracket .bot (F.bot k) where
  positive := by
    intro C u D i n _
    exact Pole.halt (t:=.bot) rfl (decide_eq_true (i u))
  negative := by intro _ _ _ _ _ h; contradiction

theorem eq (k : Nat) (x y : E) : Bracket (.eq x y) (F.eq k x y) where
  positive := by
    intro C u D i n h
    exact Pole.go rfl ((F.line (d:=.hyp x y) (decide_eq_true (i u)) rfl).run h)
  negative := by
    rintro C u D i _ ⟨d,rfl,w,e⟩
    exact Pole.halt (t:=.clashE d) rfl (by simp [Tree.check,w,e,i u])

theorem ap (s j : Nat) (y : E) : Bracket (.ap (.p s j) y) (F.atom k (.p s j) y) where
  positive := by
    intro C u D i n h
    exact Pole.go rfl (((F.atom k (.p s j) y).pos ⟨rfl,i u⟩).run h)
  negative := by
    rintro C u D i _ ⟨rfl,m⟩
    exact Pole.halt (t:=.clash (.p s j) y) rfl (by simp [Tree.check,m,i u])

theorem not (e : Bracket a X) : Bracket (.neg a) X.dual where
  positive := by
    intro C u D i n h
    have g : X.N (neg a::D) (.hyp a) := e.negative (by simp)
    exact Pole.one (f:=.notT a) rfl
      ((X.dual.pos ⟨_,rfl,g⟩).run (h.mono (List.subset_cons_of_subset _ (List.Subset.refl _))))
      (fun t w => by simp [Tree.check,w,i u])
  negative := by
    rintro C u D i _ ⟨n,rfl,h⟩
    have g : X.P (pos a::D) (.hyp a) := e.positive (by simp)
    exact Pole.one (f:=.notF a) rfl (g.run (h.mono (List.subset_cons_of_subset _ (List.Subset.refl _))))
      (fun t w => by simp [Tree.check,w,i u])

theorem and (e : Bracket a X) (j : Bracket b Y) : Bracket (.conj a b) (X.conj Y) where
  positive := by
    intro C u D i n h
    have g : X.P (pos a::pos b::D) (.hyp a) := e.positive (by simp)
    have w : Y.P (pos a::pos b::D) (.hyp b) := j.positive (by simp)
    have l : D ⊆ pos a::pos b::D := fun _ m => by simp [m]
    exact Pole.one (f:=.andT a b) rfl (((X.conj Y).pos ⟨_,_,rfl,g,w⟩).run (h.mono l))
      (fun t q => by simp [Tree.check,q,i u])
  negative := by
    rintro C u D i _ ⟨p,q,rfl,m,n⟩
    have g : X.N (neg a::D) (.hyp a) := e.negative (by simp)
    have w : Y.N (neg b::D) (.hyp b) := j.negative (by simp)
    exact Pole.two (f:=.andF a b) rfl
      ((m.mono (List.subset_cons_of_subset _ (List.Subset.refl _))).run g)
      ((n.mono (List.subset_cons_of_subset _ (List.Subset.refl _))).run w)
      (fun _ _ t v => by simp [Tree.check,t,v,i u])

theorem all {α : Type} {P : α → F k} (tag : α → E)
    (valid : ∀ v, OK k [] (tag v) (.obj s)) (fresh : ∀ n, ∃ v, tag v = .p s n)
    (e : ∀ v, Bracket (E.plug (tag v) 0 a) (P v)) :
    Bracket (.all s a) (F.all tag P) where
  positive := by
    intro C u D i n h
    refine Pole.go (b:=.app (.family (fun t => .emit s a t)) n) rfl
      (((F.all tag P).pos ⟨_,rfl,?_⟩).run h)
    intro v G j m l
    have r : (P v).P (pos (E.plug (tag v) 0 a)::G) (.hyp (E.plug (tag v) 0 a)) :=
      (e v).positive (by simp)
    exact Pole.one (f:=.allT s a (tag v)) rfl
      (r.run (l.mono (List.subset_cons_of_subset _ (List.Subset.refl _))))
      (fun _ t => by simp [Tree.check,t,j (i u),(valid v).check])
  negative := by
    rintro C u D i _ ⟨f,rfl,h⟩
    obtain ⟨v,r⟩ := fresh (bound D)
    have g : (P v).N (neg (E.plug (tag v) 0 a)::D) (.hyp (E.plug (tag v) 0 a)) :=
      (e v).negative (by simp)
    have q := ((h v).mono (List.subset_cons_of_subset _ (List.Subset.refl _))).run g
    rw [r] at q
    exact Pole.one (f:=.fresh s a (bound D)) rfl q (fun _ w => by simp [Tree.check,w,i u])

theorem beta (e : Bracket (E.plug t 0 a) X) : Bracket (.ap (.abs s a) t) X where
  positive := by
    intro C u D i n h
    have g : X.P (pos (E.plug t 0 a)::D) (.hyp (E.plug t 0 a)) := e.positive (by simp)
    exact Pole.one (f:=.betaT s a t) rfl (g.run (h.mono (List.subset_cons_of_subset _ (List.Subset.refl _))))
      (fun _ w => by simp [Tree.check,w,i u])
  negative := by
    intro C u D i v h
    have g : X.N (neg (E.plug t 0 a)::D) (.hyp (E.plug t 0 a)) := e.negative (by simp)
    exact Pole.one (f:=.betaF s a t) rfl
      (((X.pos h).mono (List.subset_cons_of_subset _ (List.Subset.refl _))).run g)
      (fun _ w => by simp [Tree.check,w,i u])

end Bracket
end RichGentzen.Direct
