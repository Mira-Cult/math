import TMLibPA.TraceFinite
import TMLibPA.TraceRemainder

namespace TMLibPA.TraceRadixArithmetic
open BeeperPA.Spec.PA BeeperPA.PAControls
open TMLibPA.TraceWitness TMLibPA.TraceOrder TMLibPA.TraceInduction
open TMLibPA.TraceArithmetic TMLibPA.TraceRemainder
set_option autoImplicit false

private theorem add_right (a b c : Term) :
    Derives (.imp (.eq a b) (.eq (.add a c) (.add b c))) := by
  let x := freshVar (a.vars ++ c.vars)
  have hx : x ∉ a.vars ++ c.vars := freshVar_not_mem _
  have ha : x ∉ a.vars := fun h => hx (List.mem_append_left _ h)
  have hc : x ∉ c.vars := fun h => hx (List.mem_append_right _ h)
  let p := Form.eq (.add a c) (.add (.var x) c)
  have h := Derives.eqSubst x a b p trivial trivial
  simp [p,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ ha,term_subst_of_not_mem _ _ _ hc] at h
  exact imp_mp_ctx h (weaken _ (Derives.eqRefl _))

private theorem front_zero (a : Term) : Derives (.eq (.mul .zero a) .zero) :=
  Derives.mp (el _ (zero_add _)) (quotient_left_zero .zero a)

private theorem front_succ (a b : Term) :
    Derives (.eq (.mul (.succ a) b) (.add (.mul a b) b)) := by
  have h := quotient_left_succ .zero b a
  exact Derives.mp (imp_syl (el _ (zero_add _)) (er _ (congr_add_left _ (zero_add _)))) h

theorem mul_comm (a b : Term) : Derives (.eq (.mul a b) (.mul b a)) := by
  let j := freshVar a.vars
  have fresh : j ∉ a.vars := freshVar_not_mem _
  let f := fun b => Form.eq (.mul a b) (.mul b a)
  let p := f (.var j)
  have sub (t : Term) : p.subst j t = f t := by
    simp [p,f,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ fresh]
  have safe (t : Term) : SafeSubst j t p := trivial
  have base : Derives (p.subst j .zero) := by
    rw [sub]
    exact eq_trans (Derives.pa5 _) (eq_symm (front_zero _))
  have step : Derives (.imp p (p.subst j (.succ (.var j)))) := by
    rw [sub]
    let v := Term.var j
    exact imp_syl (add_right _ _ a) (imp_syl
      (el _ (eq_symm (Derives.pa6 a v))) (er _ (eq_symm (front_succ v a))))
  have q := Derives.mp (Derives.mp (Derives.ind j p (safe _) (safe _)) base)
    (Derives.gen j step)
  have out := Derives.mp (Derives.allElim j b p (safe _)) q
  rwa [sub] at out

theorem equal_through (c a b : Term) :
    Derives (.imp (.eq c a) (.imp (.eq c b) (.eq a b))) := by
  let i := freshVar b.vars
  have hi : i ∉ b.vars := freshVar_not_mem _
  let p := Form.eq (.var i) b
  have e := Derives.eqSubst i c a p trivial trivial
  simpa [p,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ hi] using e

def rawSplitEq (physical base digit quotient : Term) : Form :=
  .eq physical (.add digit (.mul base quotient))

/-- Where old encoded right is already scaled by the radix, a paid
legal radix read has digit zero. Quotient and physical word remain
unbounded. This is a Hilbert proof, not a sample modulo calculation. -/
theorem scaled_has_blank_digit (st m v digit carried : Term)
    (positive : Derives (.lt .zero m)) :
    Derives (.imp (.eq st (.mul m carried))
      (.imp (rawSplitEq st m digit v) (.imp (.lt digit m) (.eq digit .zero)))) := by
  let a := Form.eq st (.mul m carried)
  let b := rawSplitEq st m digit v
  let l := Form.lt digit m
  let env := Form.and (.and a b) l
  have old : Derives (.imp env a) := imp_syl (and_left _ _) (and_left _ _)
  have new : Derives (.imp env b) := imp_syl (and_left _ _) (and_right _ _)
  have e := imp_mp_ctx (imp_syl new (equal_through _ _ _)) old
  have q₁ := congr_add_right digit (TMLibPA.TraceRadixArithmetic.mul_comm m v)
  have q₂ := eq_trans (TMLibPA.TraceRadixArithmetic.mul_comm m carried) (eq_symm (zero_add _))
  have cert : Derives (.imp env (equality digit .zero m v carried)) :=
    imp_syl e (imp_syl (el _ q₁) (er _ q₂))
  have r : Derives (.imp env (range digit .zero m)) := and_ctx (and_right _ _) (weaken _ positive)
  exact discharge_and (discharge_and
    (imp_mp_ctx (imp_syl r (remainder_unique _ _ _ _ _)) cert))

end TMLibPA.TraceRadixArithmetic
