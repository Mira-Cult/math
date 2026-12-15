import TMLibPA.TraceOrder

/-! Four-corner induction on two object-PA natural-number coordinates.
Clients supply real Hilbert proof terms for the local four corners. -/
namespace TMLibPA.TraceInductionSquare
open BeeperPA.Spec.PA BeeperPA.PAControls
open TMLibPA.TraceWitness TMLibPA.TraceInduction TMLibPA.TraceOrder
set_option autoImplicit false

theorem twoNat (i j : Nat) (F : Term → Term → Form) (u v : Term)
    (unequal : i ≠ j) (hu : j ∉ u.vars)
    (safeL : ∀ x y, SafeSubst i x (F (.var i) y))
    (safeR : ∀ x y, SafeSubst j y (F x (.var j)))
    (subL : ∀ x y, (F (.var i) y).subst i x = F x (y.subst i x))
    (subR : ∀ x y, (F x (.var j)).subst j y = F (x.subst j y) y)
    (zz : Derives (F .zero .zero))
    (zs : Derives (F .zero (.succ (.var j))))
    (sz : Derives (F (.succ (.var i)) .zero))
    (ss : Derives (.imp (F (.var i) (.var j)) (F (.succ (.var i)) (.succ (.var j))))) :
    Derives (F u v) := by
  let x := Term.var i
  let y := Term.var j
  have ji := Ne.symm unequal
  let P (t : Term) := Form.all j (F t y)
  have sub1 (t : Term) : (P x).subst i t = P t := by
    simp [P,Form.subst,ji,subL,Term.subst,x,y]
  have s1 (t : Term) (h : j ∉ t.vars) : SafeSubst i t (P x) :=
    .inr ⟨h,safeL _ _⟩
  have inner (t : Term) (fixed : j ∉ t.vars) (c : Form) (fresh : j ∉ c.freeVars)
      (z : Derives (.imp c (F t .zero)))
      (s : Derives (.imp c (F t (.succ y)))) : Derives (.imp c (P t)) := by
    have q : Derives (.imp c ((F t y).subst j .zero)) := by
      rwa [subR,term_subst_of_not_mem _ _ _ fixed]
    have r : Derives (.imp c (.imp (F t y) ((F t y).subst j (.succ y)))) := by
      rw [subR,term_subst_of_not_mem _ _ _ fixed]
      exact imp_syl s (Derives.k1 _ _)
    exact context_induction j fresh (safeR _ _) (safeR _ _) q r
  have z : Derives ((P x).subst i .zero) := by
    rw [sub1]
    exact Derives.mp (inner .zero (by simp [Term.vars]) .top
      (by simp [Form.top,Form.freeVars,Term.vars]) (weaken _ zz) (weaken _ zs))
      (Derives.eqRefl .zero)
  have js : j ∉ (.succ x : Term).vars := by simpa [x,Term.vars] using ji
  have s : Derives (.imp (P x) ((P x).subst i (.succ x))) := by
    rw [sub1]
    have tap := Derives.allElim j (.var j) (F x y) (safeSubst_var_self _ _)
    rw [form_subst_var_self] at tap
    exact inner (.succ x) js (P x) (by simp [P,Form.freeVars]) (weaken _ sz) (imp_syl tap ss)
  have complete := Derives.mp (Derives.mp (Derives.ind i (P x)
    (s1 .zero (by simp [Term.vars])) (s1 (.succ x) js)) z) (Derives.gen i s)
  have sel := Derives.mp (Derives.allElim i u (P x) (s1 u hu)) complete
  rw [sub1] at sel
  have end1 := Derives.mp (Derives.allElim j v (F u y) (safeR _ _)) sel
  rwa [subR,term_subst_of_not_mem _ _ _ hu] at end1

end TMLibPA.TraceInductionSquare
