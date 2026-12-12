import AperturePortSpectrum

/-! A pointwise interval theorem also for arbitrary ℕ-branching trees.
No computable enumeration of ranks, nor a code for the input tree, is
assumed. We use a classical bijection onto an infinite initial segment. -/
namespace Aperture.PositivePort.Interval
open Descent Tree Segment
variable {A B : Order} {k : Nat}

def nat : Order :=
  ⟨Nat.lt,Nat.decLt,Nat.lt_irrefl,Nat.lt_trans,
   fun x y => by change x = y ∨ x < y ∨ y < x; omega,Nat.lt_wfRel.wf⟩

theorem infinite (A : Order) : descent nat ≼ descent A := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,s⟩ := (initial nat _).mp bad
  obtain ⟨u⟩ := starts (Tree.trans s.1 (point _ _).le)
  exact Rows.finite x u.seq (u.last s) (fun _ _ => inject u.strict)

inductive Ray (P : Nat → Prop) (f : Nat → Nat) : Nat → Prop
  | start {x} : ¬P x → Ray P f x
  | step {x} : Ray P f x → Ray P f (f x)

/-- Move along the f-rays starting at missing points; fix all other
points. Even when f hits only a proper subset of the desired segment
this produces a bijection onto the *entire* segment. -/
theorem bijection (P : Nat → Prop) (f : Nat → Nat)
    (inj : ∀ x y, f x = f y → x=y) (ran : ∀ x, P (f x)) :
    ∃ g : Nat → Nat, (∀ x y, g x = g y → x=y) ∧ (∀ x, P (g x)) ∧
      ∀ y, P y → ∃ x, g x = y := by
  classical
  let g x := if Ray P f x then f x else x
  refine ⟨g,?_,?_,?_⟩
  · intro x y e
    dsimp only [g] at e
    split at e <;> split at e
    · exact inj x y e
    · subst y; exact (‹¬Ray P f (f x)› (.step (by assumption))).elim
    · subst x; exact (‹¬Ray P f (f y)› (.step (by assumption))).elim
    · exact e
  · intro x
    by_cases r : Ray P f x
    · rw [show g x = f x from ite_eq_left r];exact ran x
    · rw [show g x = x from ite_eq_right r]
      exact Classical.byContradiction (fun n => r (.start n))
  · intro y h
    by_cases r : Ray P f y
    · cases r with
      | start n => exact (n h).elim
      | step s => exact ⟨_,ite_eq_left s⟩
    · exact ⟨y,ite_eq_right r⟩

theorem relabel {t : T} (S : Nat → Prop) (f : Nat → Nat)
    (step : ∀ x, S x → ∀ y, A.lt y x → S y ∧ B.lt (f y) (f x)) :
    ∀ P Q, Descent.bounded A t P → (∀ x, P x → S x ∧ Q (f x)) → Descent.bounded B t Q := by
  induction t with
  | leaf => intros;trivial
  | node v ih =>
    intro P Q b r i
    obtain ⟨x,hx,u⟩ := b i
    have w := r _ hx
    exact ⟨f x,w.2,ih i _ _ u (step x w.1)⟩

theorem chart (x : Nat) (s : descent nat ≼ position B x) :
    ∃ A : Order, Same (descent A) (position B x) := by
  obtain ⟨u⟩ := starts (Tree.trans s (point _ _).le)
  have all (i) : B.lt (u.seq i) x :=
    (reflects B _ _).mpr (fun e => point nat i (Tree.trans s (Tree.trans e (u.eq i).2)))
  obtain ⟨g,inj,ran,onto⟩ := bijection (below B x) u.seq (fun _ _ => inject u.strict) all
  let A : Order := {
    lt := fun a b => B.lt (g a) (g b)
    test := fun _ _ => B.test _ _
    irrefl := fun _ => B.irrefl _
    trans := fun r t => B.trans r t
    total := fun a b => (B.total (g a) (g b)).imp_left (inj a b)
    wf := InvImage.wf g B.wf }
  refine ⟨A,?_,?_⟩
  · refine compareRanks B ?_ (positionSpec B x).2
    exact relabel (A := A) whole g (fun _ _ _ h => ⟨True.intro,h⟩) _ _
      (rootBound A) (fun i _ => ⟨True.intro,ran i⟩)
  · classical
    let v (b : Nat) := if h : below B x b then Classical.choose (onto b h) else 0
    have inv {b} (h : below B x b) : g (v b) = b := by
      dsimp only [v];rw [dite_eq_left h]
      exact Classical.choose_spec (onto b h)
    refine compareRanks A ?_ (rootCovers A)
    refine relabel (A := B) (below B x) v ?_ _ _ (positionSpec B x).1
      (fun _ h => ⟨h,True.intro⟩)
    intro a ha b h
    have hb : below B x b := B.trans h ha
    refine ⟨hb,?_⟩
    change B.lt (g (v b)) (g (v a))
    rw [inv hb,inv ha]
    exact h

theorem allRanks (kg : 3 ≤ k) (full : Bool) (t : T) :
    descent nat ≼ t ∧ Earlier t (Levels.level k full) ↔
      ∃ i : Levels.Present k, Same t (descent (Levels.order i)) := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨i,r⟩ := Classical.not_forall.mp (mt (Levels.strict kg full _).mpr h)
    obtain ⟨x,s⟩ := (initial (Levels.order i) _).mp r
    obtain ⟨A,e⟩ := chart x (Tree.trans v s.1)
    obtain ⟨j,⟨m⟩⟩ := initialStock (by omega) i x e
    have l : Same (descent A) (descent (Levels.order j)) :=
      ⟨Segment.fits (f := m.go) (fun {_ _} z => (m.rel _ _).mpr z),
       Segment.fits (f := m.back) (by intro a b z;rw [← m.rel,m.right,m.right];exact z)⟩
    exact ⟨j,Tree.trans s.1 (Tree.trans e.2 l.1),Tree.trans l.2 (Tree.trans e.1 s.2)⟩
  · rintro ⟨i,s⟩
    exact ⟨Tree.trans (infinite _) s.2,fun h => Levels.proper kg i full (Tree.trans h s.1)⟩

end Aperture.PositivePort.Interval
