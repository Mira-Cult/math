import TMLibPA.TraceRemainder
import TMLibPA.Trace3Seed

/-! Functionality of the original object-PA beta row, with the original
quotient binder, bound, and multiplication orientation. -/
namespace TMLibPA.TraceBeta
open BeeperPA.Spec.PA BeeperPA.Spec.TraceEncoding BeeperPA.PAControls TMLibPA.TraceWitness
open TMLibPA.TraceInduction TMLibPA.TraceOrder TMLibPA.TraceArithmetic TMLibPA.TraceRemainder
set_option autoImplicit false

def quotient (x : Nat) (b m r : Term) : Form :=
  .and (.lt (.var x) (.succ b)) (.eq b (.add (.mul (.var x) m) r))
def beta (x : Nat) (b m r : Term) : Form :=
  .and (.lt r m) (.ex x (quotient x b m r))

private theorem quotient_sub (x : Nat) (b m r t : Term)
    (hb : x ∉ b.vars) (hm : x ∉ m.vars) (hr : x ∉ r.vars) :
    (quotient x b m r).subst x t =
      .and (.lt t (.succ b)) (.eq b (.add (.mul t m) r)) := by
  simp [quotient,Form.and,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ hb,
    term_subst_of_not_mem _ _ _ hm,term_subst_of_not_mem _ _ _ hr]

private theorem quotient_fresh {x y : Nat} {b m r : Term} (hxy : x ≠ y)
    (hb : x ∉ b.vars) (hm : x ∉ m.vars) (hr : x ∉ r.vars) :
    x ∉ (quotient y b m r).freeVars := by
  simp [quotient,Form.and,Form.freeVars,Term.vars,hxy,hb,hm,hr]

theorem rename_beta (x y : Nat) (b m r : Term) (neq : x ≠ y)
    (xb : x ∉ b.vars) (xm : x ∉ m.vars) (xr : x ∉ r.vars)
    (yb : y ∉ b.vars) (ym : y ∉ m.vars) (yr : y ∉ r.vars) :
    Derives (.imp (beta x b m r) (beta y b m r)) := by
  have step : Derives (.imp (quotient x b m r) (.ex y (quotient y b m r))) := by
    have h := ex_enter y (.var x) (quotient y b m r) ⟨trivial,trivial⟩
    rwa [quotient_sub y _ _ _ _ yb ym yr] at h
  have fresh : x ∉ (Form.ex y (quotient y b m r)).freeVars := by
    simp [Form.ex,Form.freeVars,quotient_fresh neq xb xm xr]
  exact and_ctx (and_left _ _) (imp_syl (and_right _ _) (ex_close x fresh step))

private theorem equal_via (c a d : Term) :
    Derives (.imp (.eq c a) (.imp (.eq c d) (.eq a d))) := by
  let i := freshVar d.vars
  have hi : i ∉ d.vars := freshVar_not_mem d.vars
  let p := Form.eq (.var i) d
  have er := Derives.eqSubst i c a p trivial trivial
  simpa [p,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ hi] using er

private theorem quotients_agree (x y : Nat) (b m r s : Term) :
    Derives (.imp (range r s m) (.imp (quotient x b m r)
      (.imp (quotient y b m s) (.eq r s)))) := by
  let g := range r s m
  let p := quotient x b m r
  let q := quotient y b m s
  let ctx := Form.and (.and g p) q
  have ranges : Derives (.imp ctx g) := imp_syl (and_left _ _) (and_left _ _)
  have ex : Derives (.imp ctx (.eq b (.add (.mul (.var x) m) r))) :=
    imp_syl (imp_syl (and_left _ _) (and_right _ _)) (and_right _ _)
  have ey : Derives (.imp ctx (.eq b (.add (.mul (.var y) m) s))) :=
    imp_syl (and_right _ _) (and_right _ _)
  have joins := imp_mp_ctx (imp_syl ex (equal_via _ _ _)) ey
  have sums : Derives (.imp ctx (equality r s m (.var x) (.var y))) :=
    imp_syl joins (imp_syl (el _ (TMLibPA.TraceArithmetic.add_comm _ _))
      (er _ (TMLibPA.TraceArithmetic.add_comm _ _)))
  have answer := imp_mp_ctx (imp_syl ranges (remainder_unique r s m (.var x) (.var y))) sums
  exact discharge_and (discharge_and answer)

theorem functional_beta_distinct (x y : Nat) (b m r s : Term) (neq : x ≠ y)
    (xb : x ∉ b.vars) (xm : x ∉ m.vars) (xr : x ∉ r.vars) (xs : x ∉ s.vars)
    (yb : y ∉ b.vars) (ym : y ∉ m.vars) (yr : y ∉ r.vars) (ys : y ∉ s.vars) :
    Derives (.imp (.and (beta x b m r) (beta y b m s)) (.eq r s)) := by
  let g := range r s m
  let p := quotient x b m r
  let q := quotient y b m s
  let result := Form.eq r s
  have first : Derives (.imp q (.imp (.and g p) result)) :=
    imp_swap (imp_mp_ctx (imp_syl (and_left _ _) (quotients_agree x y b m r s))
      (and_right _ _))
  have yFresh : y ∉ (Form.imp (.and g p) result).freeVars := by
    simp [g,p,result,range,Form.and,Form.freeVars,yr,ys,ym,quotient_fresh (Ne.symm neq) yb ym yr]
  have second : Derives (.imp p (.imp (.and g (.ex y q)) result)) := by
    have h := imp_swap (ex_close y yFresh first)
    have gp : Derives (.imp (.and (Form.and g (.ex y q)) p) (.and g p)) :=
      and_ctx (imp_syl (and_left _ _) (and_left _ _)) (and_right _ _)
    have ey : Derives (.imp (.and (Form.and g (.ex y q)) p) (.ex y q)) :=
      imp_syl (and_left _ _) (and_right _ _)
    exact imp_swap (discharge_and (imp_mp_ctx (imp_syl gp h) ey))
  have xFresh : x ∉ (Form.imp (.and g (.ex y q)) result).freeVars := by
    simp [g,q,result,range,Form.and,Form.ex,Form.freeVars,xr,xs,xm,quotient_fresh neq xb xm xs]
  have both := ex_close x xFresh second
  let c := Form.and (beta x b m r) (beta y b m s)
  have cors : Derives (.imp c (.and g (.ex y q))) :=
    and_ctx (and_ctx (imp_syl (and_left _ _) (and_left _ _)) (imp_syl (and_right _ _) (and_left _ _)))
      (imp_syl (and_right _ _) (and_right _ _))
  exact imp_mp_ctx (imp_syl (imp_syl (and_left _ _) (and_right _ _)) both) cors

theorem functional_beta (x : Nat) (b m r s : Term)
    (xb : x ∉ b.vars) (xm : x ∉ m.vars) (xr : x ∉ r.vars) (xs : x ∉ s.vars) :
    Derives (.imp (.and (beta x b m r) (beta x b m s)) (.eq r s)) := by
  let used := x :: b.vars ++ m.vars ++ r.vars ++ s.vars
  let y := freshVar used
  have h : y ∉ used := freshVar_not_mem _
  have ⟨yx,yb,ym,yr,ys⟩ : y ≠ x ∧ y ∉ b.vars ∧ y ∉ m.vars ∧ y ∉ r.vars ∧ y ∉ s.vars := by
    simpa [used,List.mem_append,not_or] using h
  have move := rename_beta x y b m s (Ne.symm yx) xb xm xs yb ym ys
  exact imp_syl (and_ctx (and_left _ _) (imp_syl (and_right _ _) move))
    (functional_beta_distinct x y b m r s (Ne.symm yx) xb xm xr xs yb ym yr ys)

theorem stock_beta_functional (b c idx r s : Term)
    (hb : 11 ∉ b.vars) (hc : 11 ∉ c.vars) (hi : 11 ∉ idx.vars)
    (hr : 11 ∉ r.vars) (hs : 11 ∉ s.vars) :
    Derives (.imp (.and (betaForm b c idx r) (betaForm b c idx s)) (.eq r s)) := by
  let m := Term.add (.num 1) (.mul (.add idx (.num 1)) c)
  have hm : 11 ∉ m.vars := by simp [m,Term.vars,BeeperPA.PATrace.vars_num,hc,hi]
  exact functional_beta 11 b m r s hb hm hr hs

end TMLibPA.TraceBeta
