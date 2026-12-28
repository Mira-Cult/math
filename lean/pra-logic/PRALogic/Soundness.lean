import PRALogic.Derives
import PRALogic.Semantics

/-! Soundness in arbitrary PRA models, not merely natural-number semantics. -/
namespace Aperture.PRA.Object
open Bridge

variable {M : Type} [Ops M] {A : Theory} {Γ : List Fm} {p : Fm}

def Satisfies (M : Type) [Ops M] (A : Theory) :=
  ∀ p, A p → ∀ ν : Nat → M, p.holds ν

def Assume (ν : Nat → M) (Γ : List Fm) := ∀ q, q ∈ Γ → q.holds ν

theorem Assume.more {ν : Nat → M} (h : Assume ν Γ) (a : p.holds ν) :
    Assume ν (p::Γ) := by
  intro q e
  cases List.mem_cons.mp e with
  | inl x => subst q; exact a
  | inr x => exact h _ x

theorem Assume.agree {ν μ : Nat → M} (h : Assume ν Γ) (e : Agree ν μ (scope Γ)) :
    Assume μ Γ := fun q a => (q.holdsAgree _ _ (e.mono (covers a))).mp (h q a)

def replace (ν : Nat → M) (k : Nat) (x : M) (i : Nat) := if i = k then x else ν i

omit [Ops M] in
theorem replaceEq (ν : Nat → M) (k : Nat) (x : M) : replace ν k x k = x := by
  simp [replace]

omit [Ops M] in
theorem replaceAgree (ν : Nat → M) (k : Nat) (x : M) : Agree ν (replace ν k x) k := by
  intro i h
  simp [replace,Nat.ne_of_lt h]

omit [Ops M] in
theorem extendAgree (ν : Nat → M) (k : Nat) (x t : M) :
    Agree (extend t ν) (extend t (replace ν k x)) k := by
  intro i h
  cases i with
  | zero => rfl
  | succ i => exact replaceAgree ν k x i (Nat.lt_trans (Nat.lt_succ_self _) h)

variable [Model M]

theorem sound (d : Derives A Γ p) (a : Satisfies M A) (ν : Nat → M) (h : Assume ν Γ) :
    p.holds ν := by
  induction d generalizing ν with
  | hyp e => exact h _ e
  | weaken sub _ ih => exact ih ν (fun q e => h _ (sub q e))
  | inst x σ => exact (Fm.holdsSub _ _ _).mpr (a _ x _)
  | refl => exact Eq.refl _
  | symm _ e => exact Eq.symm (e _ h)
  | trans _ _ e f => exact Eq.trans (e _ h) (f _ h)
  | cong f _ ih => exact congrArg (eval f) (funext fun i => ih i _ h)
  | nz t => rw [Fm.holdsNeg,Fm.holds,Tm.valSucc,Tm.valZero]; exact Equations.nz _
  | inj _ e =>
    have u := e _ h
    rw [Fm.holds,Tm.valSucc,Tm.valSucc] at u
    exact Equations.inj _ _ u
  | zero v => rw [Fm.holds,Tm.valZero]; exact Equations.zero _
  | proj i v => exact Equations.proj _ _
  | comp f g v => exact Equations.comp _ _ _
  | recZ b r v =>
    simp only [Fm.holds,Tm.val,valPush,Tm.valZero]
    exact Equations.recZ _ _ _
  | recS b r t v =>
    simp only [Fm.holds,Tm.val,valPush,Tm.valSucc]
    exact Equations.recS _ _ _ _
  | falseE _ e => exact False.elim (e _ h)
  | impI _ e => exact fun x => e ν (h.more x)
  | impE _ _ e f => exact (e ν h) (f ν h)
  | classical _ e => exact Classical.byContradiction (fun x => e ν (h.more x))
  | @induction Γ p t k fresh _ _ base step =>
    rw [Fm.holdsPlug]
    refine Model.induction _ (p.isQF ν) ?_ ?_ (t.val ν)
    · have z := (p.holdsPlug ν _).mp (base ν h)
      rw [Tm.valZero] at z
      exact z
    · intro i ih
      let μ := replace ν k i
      have hg := h.agree ((replaceAgree ν k i).mono
        (Nat.le_trans (Nat.le_max_left _ _) fresh))
      have shift (t : M) : p.holds (extend t ν) ↔ p.holds (extend t μ) :=
        p.holdsAgree _ _ ((extendAgree ν k i t).mono (Nat.le_trans (Nat.le_max_right _ _) fresh))
      have head : (p.plug (.var k)).holds μ := by
        rw [Fm.holdsPlug,Tm.val,show μ k = i from replaceEq _ _ _]
        exact (shift i).mp ih
      have hs := (p.holdsPlug μ _).mp (step μ (hg.more head))
      rw [Tm.valSucc,Tm.val,show μ k = i from replaceEq _ _ _] at hs
      exact (shift _).mpr hs

#print axioms sound

end Aperture.PRA.Object
