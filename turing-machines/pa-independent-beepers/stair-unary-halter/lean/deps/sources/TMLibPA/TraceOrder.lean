import TMLibPA.TraceInduction

/-! A micro-library of derived order facts **inside** this PA.
No transfer of facts from Lean's Nat evaluation is used. -/
namespace TMLibPA.TraceOrder
open BeeperPA.Spec.PA BeeperPA.PAControls TMLibPA.TraceWitness TMLibPA.TraceInduction
set_option autoImplicit false

theorem weaken (g : Form) {p : Form} (h : Derives p) : Derives (.imp g p) :=
  Derives.mp (Derives.k1 p g) h

private theorem or_apply {g a b r : Form}
    (cases : Derives (.imp g (.or a b)))
    (ha : Derives (.imp g (.imp a r))) (hb : Derives (.imp g (.imp b r))) :
    Derives (.imp g r) :=
  imp_mp_ctx (imp_swap (or_elim (imp_swap ha) (imp_swap hb))) cases

private theorem succ_eq (a b : Term) : Derives (.imp (.eq a b) (.eq (.succ a) (.succ b))) := by
  let x := freshVar a.vars
  have hx : x ∉ a.vars := freshVar_not_mem a.vars
  let p := Form.eq (.succ a) (.succ (.var x))
  have h := Derives.eqSubst x a b p trivial trivial
  simp [p,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ hx] at h
  exact imp_mp_ctx h (weaken _ (Derives.eqRefl _))

def succLT (a b : Term) : Form :=
  .iff (.lt (.succ a) (.succ b)) (.lt a b)

private theorem succ_base (a : Term) : Derives (succLT a .zero) := by
  apply and_intro
  · exact imp_syl (iff_mp (Derives.ltSucc (.succ a) .zero))
      (or_elim
        (Derives.mp (ex_falso _ _) (Derives.ltZero _))
        (Derives.mp (ex_falso _ _) (Derives.pa1 _)))
  · exact Derives.mp (ex_falso _ _) (Derives.ltZero _)

private theorem succ_advance (a b : Term) : Derives (.imp (succLT a b) (succLT a (.succ b))) := by
  let g := succLT a b
  have fwd : Derives (.imp g (.imp (.lt (.succ a) (.succ (.succ b))) (.lt a (.succ b)))) := by
    let f := Form.lt (.succ a) (.succ (.succ b))
    let ctx := Form.and g f
    have cases : Derives (.imp ctx (.or (.lt (.succ a) (.succ b)) (.eq (.succ a) (.succ b)))) :=
      imp_syl (and_right _ _) (iff_mp (Derives.ltSucc _ _))
    have left : Derives (.imp ctx (.imp (.lt (.succ a) (.succ b)) (.lt a b))) :=
      imp_syl (and_left _ _) (and_left _ _)
    have both : Derives (.imp ctx (.or (.lt a b) (.eq a b))) :=
      or_apply cases (imp_syl left (TraceInduction.postComp _ (or_inl_imp _ _)))
        (weaken _ (imp_syl (Derives.pa2 _ _) (or_inr_imp _ _)))
    exact discharge_and (imp_syl both (iff_mpr (Derives.ltSucc _ _)))
  have bwd : Derives (.imp g (.imp (.lt a (.succ b)) (.lt (.succ a) (.succ (.succ b))))) := by
    let f := Form.lt a (.succ b)
    let ctx := Form.and g f
    have cases : Derives (.imp ctx (.or (.lt a b) (.eq a b))) :=
      imp_syl (and_right _ _) (iff_mp (Derives.ltSucc _ _))
    have left : Derives (.imp ctx (.imp (.lt a b) (.lt (.succ a) (.succ b)))) :=
      imp_syl (and_left _ _) (and_right _ _)
    have both : Derives (.imp ctx (.or (.lt (.succ a) (.succ b)) (.eq (.succ a) (.succ b)))) :=
      or_apply cases (imp_syl left (TraceInduction.postComp _ (or_inl_imp _ _)))
        (weaken _ (imp_syl (succ_eq _ _) (or_inr_imp _ _)))
    exact discharge_and (imp_syl both (iff_mpr (Derives.ltSucc _ _)))
  exact and_ctx fwd bwd

theorem succ_lt_succ (a b : Term) : Derives (succLT a b) := by
  let x := freshVar a.vars
  have hx : x ∉ a.vars := freshVar_not_mem a.vars
  let p := succLT a (.var x)
  have sub (t : Term) : p.subst x t = succLT a t := by
    simp [p,succLT,Form.iff,Form.and,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ hx]
  have safe (t : Term) : SafeSubst x t p := by
    simp [p,succLT,Form.iff,Form.and,SafeSubst]
  have base : Derives (p.subst x .zero) := by rw [sub]; exact succ_base a
  have step : Derives (.imp p (p.subst x (.succ (.var x)))) := by
    rw [sub]
    exact succ_advance a (.var x)
  have all := Derives.mp (Derives.mp (Derives.ind x p (safe .zero) (safe _)) base)
    (Derives.gen x step)
  have app := Derives.mp (Derives.allElim x b p (safe b)) all
  rwa [sub] at app

/-- An actual Hilbert induction restricted to a retained endpoint. The
local advance is required only strictly before the reached cutoff. -/
theorem bounded_induction (j : Nat) (g p : Form) (limit : Term)
    (fixed : j ∉ g.freeVars) (limit_fixed : j ∉ limit.vars)
    (succ_safe : SafeSubst j (.succ (.var j)) p)
    (base : Derives (.imp g (p.subst j .zero)))
    (advance : Derives (.imp g (.imp (.lt (.var j) limit)
      (.imp p (p.subst j (.succ (.var j))))))) :
    Derives (.imp g (.bAll j (.succ limit) p)) := by
  let v := Term.var j
  let bound := Form.lt v (.succ limit)
  let inv := Form.imp bound p
  let atNext := p.subst j (.succ v)
  have invZero : inv.subst j .zero = .imp (.lt .zero (.succ limit)) (p.subst j .zero) := by
    simp [inv,bound,v,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ limit_fixed]
  have invNext : inv.subst j (.succ v) = .imp (.lt (.succ v) (.succ limit)) atNext := by
    simp [inv,bound,v,atNext,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ limit_fixed]
  have init : Derives (.imp g (inv.subst j .zero)) := by
    rw [invZero]
    exact imp_syl base (Derives.k1 _ _)
  let s := Form.lt (.succ v) (.succ limit)
  let l := Form.lt v limit
  let gi := Form.and g inv
  let gis := Form.and gi s
  have vl : Derives (.imp gis l) :=
    imp_syl (and_right _ _) (iff_mp (succ_lt_succ v limit))
  have vb : Derives (.imp gis bound) :=
    imp_syl vl (imp_syl (or_inl_imp _ _) (iff_mpr (Derives.ltSucc v limit)))
  have useInv : Derives (.imp gis inv) :=
    imp_syl (and_left _ _) (and_right _ _)
  have proveP : Derives (.imp gis p) :=
    imp_mp_ctx useInv vb
  have useAdvance : Derives (.imp gis (.imp l (.imp p atNext))) :=
    imp_syl (imp_syl (and_left _ _) (and_left _ _)) advance
  have nextP := imp_mp_ctx (imp_mp_ctx useAdvance vl) proveP
  have step : Derives (.imp g (.imp inv (inv.subst j (.succ v)))) := by
    rw [invNext]
    exact discharge_and (discharge_and nextP)
  exact context_induction j fixed (safeSubst_of_vars_nil _ rfl _) ⟨trivial,succ_safe⟩ init step

/-- Existential introduction available under any fixed outer context. -/
theorem ex_enter (x : Nat) (s : Term) (p : Form) (safe : SafeSubst x s p) :
    Derives (.imp (p.subst x s) (.ex x p)) :=
  imp_syl (dni _) (contrapos (Derives.allElim x s (.neg p) safe))

end TMLibPA.TraceOrder
