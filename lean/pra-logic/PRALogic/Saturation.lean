import PRALogic.Soundness
import PRALogic.Enumeration

/-!
Completeness for the quantifier-free induction *rule*. If a given finite
context forces the base and refutes the target of an induction, consistency
allows a new variable witnessing failure of the step. We schedule this test
for every pair of a matrix and an endpoint. This is a metatheorem, never
invoked as a numerical proof search by a clock.
-/
namespace Aperture.PRA.Object
open Bridge

def Consistent (A : Theory) (Γ : List Fm) := ¬ Derives A Γ .bot

def Counter (Γ : List Fm) (p : Fm) (t : Tm) : Prop :=
  (p.plug .zero).neg ∈ Γ ∨ p.plug t ∈ Γ ∨
    ∃ k, p.plug (.var k) ∈ Γ ∧ (p.plug (.succ (.var k))).neg ∈ Γ

def Ext (Γ Δ : List Fm) := ∀ q, q ∈ Γ → q ∈ Δ

variable {A : Theory} {Γ Δ : List Fm} {p q : Fm}

theorem Ext.refl (Γ : List Fm) : Ext Γ Γ := fun _ h => h
theorem Ext.more (p : Fm) (Γ : List Fm) : Ext Γ (p::Γ) := fun _ h => List.mem_cons_of_mem _ h
theorem Ext.trans {Ξ : List Fm} (h : Ext Γ Δ) (e : Ext Δ Ξ) : Ext Γ Ξ :=
  fun _ m => e _ (h _ m)

theorem Consistent.resolve (h : Consistent A Γ) (p : Fm) :
    ∃ Δ, Consistent A Δ ∧ Ext Γ Δ ∧ (p ∈ Δ ∨ p.neg ∈ Δ) := by
  by_cases pos : Consistent A (p::Γ)
  · exact ⟨_,pos,.more _ _,.inl (List.mem_cons_self ..)⟩
  · refine ⟨p.neg::Γ,?_,.more _ _,.inr (List.mem_cons_self ..)⟩
    intro d
    exact h (.impE (.impI (Classical.byContradiction pos)) (.classical d))

theorem Consistent.witness (h : Consistent A Γ) (p : Fm) (t : Tm) :
    ∃ Δ, Consistent A Δ ∧ Ext Γ Δ ∧ Counter Δ p t := by
  by_cases neg : Consistent A ((p.plug .zero).neg::Γ)
  · exact ⟨_,neg,.more _ _,.inl (List.mem_cons_self ..)⟩
  by_cases pos : Consistent A (p.plug t::Γ)
  · exact ⟨_,pos,.more _ _,.inr (.inl (List.mem_cons_self ..))⟩
  let k := cut Γ p
  refine ⟨(p.plug (.succ (.var k))).neg :: p.plug (.var k) :: Γ,?_,
    (Ext.more _ _).trans (.more _ _),.inr (.inr ⟨k,by simp,by simp⟩)⟩
  intro d
  have base : Derives A Γ (p.plug .zero) := .classical (Classical.byContradiction neg)
  have target := Derives.induction p t k (Nat.le_refl _) base (.classical d)
  exact h (.impE (.impI (Classical.byContradiction pos)) target)

structure Stage (A : Theory) where
  context : List Fm
  good : Consistent A context

namespace Stage
variable (s : Stage A)

theorem enlarged (n : Nat) :
    ∃ u : Stage A, Ext s.context u.context ∧
      ((enumerate n).1 ∈ u.context ∨ (enumerate n).1.neg ∈ u.context) ∧
      Counter u.context (enumerate n).1 (enumerate n).2 := by
  obtain ⟨Δ,h,e,choice⟩ := s.good.resolve (enumerate n).1
  obtain ⟨Ξ,g,m,test⟩ := h.witness (enumerate n).1 (enumerate n).2
  exact ⟨⟨Ξ,g⟩,e.trans m,choice.imp (m _) (m _),test⟩

noncomputable def stages : Nat → Stage A
  | 0 => s
  | n+1 => Classical.choose ((stages n).enlarged n)

theorem next (n : Nat) :
    Ext (s.stages n).context (s.stages (n+1)).context ∧
      ((enumerate n).1 ∈ (s.stages (n+1)).context ∨
        (enumerate n).1.neg ∈ (s.stages (n+1)).context) ∧
      Counter (s.stages (n+1)).context (enumerate n).1 (enumerate n).2 :=
  Classical.choose_spec ((s.stages n).enlarged n)

theorem monotone {m n : Nat} (h : m ≤ n) :
    Ext (s.stages m).context (s.stages n).context := by
  induction h with
  | refl => exact .refl _
  | step _ ih => exact ih.trans (s.next _).1

def Has (p : Fm) := ∃ n, Derives A (s.stages n).context p

theorem fromMember {n : Nat} (h : p ∈ (s.stages n).context) : s.Has p := ⟨n,.hyp h⟩

theorem liftProof {n m : Nat} (l : n ≤ m) (h : Derives A (s.stages n).context p) :
    Derives A (s.stages m).context p := .weaken (s.monotone l) h

theorem noBot : ¬ s.Has .bot := by
  rintro ⟨n,d⟩; exact (s.stages n).good d

theorem elim (d : s.Has (.imp p q)) (e : s.Has p) : s.Has q := by
  obtain ⟨n,a⟩ := d
  obtain ⟨m,b⟩ := e
  exact ⟨max n m,.impE (s.liftProof (Nat.le_max_left _ _) a)
    (s.liftProof (Nat.le_max_right _ _) b)⟩

theorem clash (a : s.Has p.neg) (b : s.Has p) : False := s.noBot (s.elim a b)

theorem total (p : Fm) : s.Has p ∨ s.Has p.neg := by
  have h := (s.next (number (p,.zero))).2.1
  rw [enumerated] at h
  exact h.imp (fun e => s.fromMember e) (fun e => s.fromMember e)

theorem imp (p q : Fm) : s.Has (.imp p q) ↔ (s.Has p → s.Has q) := by
  refine ⟨s.elim,?_⟩
  intro t
  cases s.total p with
  | inl a =>
    obtain ⟨n,d⟩ := t a
    exact ⟨n,.impI (.weaken (Ext.more _ _) d)⟩
  | inr b =>
    obtain ⟨n,d⟩ := b
    exact ⟨n,.impI (.falseE (.impE (.weaken (Ext.more _ _) d) (.hyp (List.mem_cons_self ..))))⟩

theorem sufficient (p : Fm) (t : Tm) (base : s.Has (p.plug .zero))
    (step : ∀ i, s.Has (p.plug (.var i)) → s.Has (p.plug (.succ (.var i)))) :
    s.Has (p.plug t) := by
  have h := (s.next (number (p,t))).2.2
  rw [enumerated] at h
  rcases h with b | e | ⟨i,a,c⟩
  · exact False.elim (s.clash (s.fromMember b) base)
  · exact s.fromMember e
  · exact False.elim (s.clash (s.fromMember c) (step i (s.fromMember a)))

theorem refl (t : Tm) : s.Has (.eq t t) := ⟨0,.refl t⟩

theorem symm {t u : Tm} (h : s.Has (.eq t u)) : s.Has (.eq u t) := by
  obtain ⟨n,d⟩ := h
  exact ⟨n,.symm d⟩

theorem trans {t u v : Tm} (h : s.Has (.eq t u)) (e : s.Has (.eq u v)) :
    s.Has (.eq t v) := by
  obtain ⟨n,d⟩ := h
  obtain ⟨m,f⟩ := e
  exact ⟨max n m,.trans (s.liftProof (Nat.le_max_left _ _) d)
    (s.liftProof (Nat.le_max_right _ _) f)⟩

theorem congruence {k} (f : PR k) {v w : Fin k → Tm}
    (h : ∀ i, s.Has (.eq (v i) (w i))) : s.Has (.eq (.op f v) (.op f w)) := by
  let n i := Classical.choose (h i)
  exact ⟨supFin n,.cong f (fun i => s.liftProof (leSup n i) (Classical.choose_spec (h i)))⟩

#print axioms sufficient
end Stage
end Aperture.PRA.Object
