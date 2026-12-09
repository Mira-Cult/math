import TMLibPA.LeastOrigin
import TMLibPA.Euclidean

namespace TMLibPA.BoundedObjectInduction
open BeeperPA.Spec.PA BeeperPA.PAControls TMLibPA.CertifiedArithmetic
open TMLibPA.QuantifierBounds TMLibPA.LeastOrigin TMLibPA.Euclidean
set_option autoImplicit false

theorem strictS_inverse (a b : Term) :
    Derives (.imp (.lt (.succ a) (.succ b)) (.lt a b)) := by
  let i := freshVar a.vars
  have hva : i ∉ a.vars := freshVar_not_mem _
  let F (t : Term) := Form.imp (.lt (.succ a) (.succ t)) (.lt a t)
  refine by_substitution_induction i F ?_ ?_ ?_ ?_ b
  · intro t
    simp [F,Form.subst,Term.subst,term_subst_fixed _ _ _ hva]
  · intro t; exact ⟨trivial,trivial⟩
  · exact imp_syl (iff_mp (.ltSucc _ _))
      (or_elim (.mp (ex_falso _ _) (.ltZero _)) (.mp (ex_falso _ _) (.pa1 _)))
  · let v := Term.var i
    let O := Form.or (.lt (.succ a) (.succ v)) (.eq (.succ a) (.succ v))
    let C := Form.and (F v) O
    have one : Derives (.imp C (.imp (.lt (.succ a) (.succ v)) (.lt a (.succ v)))) :=
      imp_syl (and_left _ _) (postComp _ (lt_extend a v))
    have equality : Derives (.imp (.eq a v) (.lt a (.succ v))) :=
      imp_syl (or_inr_imp _ _) (iff_mpr (.ltSucc _ _))
    have two : Derives (.imp C (.imp (.eq (.succ a) (.succ v)) (.lt a (.succ v)))) :=
      weaken _ (imp_syl (.pa2 _ _) equality)
    exact imp_syl (discharge_and (or_ctx (and_right _ _) one two))
      (preComp _ (iff_mp (.ltSucc _ _)))

/-- Compile finite induction bounded by a fixed actual PA term. The
bound and the outer data source cannot mention the moving index. -/
theorem bounded (x : Nat) (g p : Form) (limit : Term)
    (gfree : x ∉ g.freeVars) (lfree : x ∉ limit.vars)
    (base : Derives (.imp g (p.subst x .zero)))
    (step : Derives (.imp g (.imp (.lt (.var x) limit)
        (.imp p (p.subst x (.succ (.var x))))))) :
    Derives (.imp g (.bAll x (.succ limit) p)) := by
  let v := Term.var x
  let cap := Form.lt v (.succ limit)
  let I := Form.imp cap p
  let next := p.subst x (.succ v)
  have isub (t : Term) : I.subst x t = .imp (.lt t (.succ limit)) (p.subst x t) := by
    simp [I,cap,v,Form.subst,Term.subst,term_subst_fixed _ _ _ lfree]
  have start : Derives (.imp g (I.subst x .zero)) := by
    rw [isub]
    exact imp_syl base (.k1 _ _)
  let C := Form.and (Form.and g I) (.lt (.succ v) (.succ limit))
  have lt : Derives (.imp C (.lt v limit)) :=
    imp_syl (and_right _ _) (strictS_inverse _ _)
  have inside : Derives (.imp C cap) := imp_syl lt (lt_extend _ _)
  have old : Derives (.imp C p) :=
    imp_mp_ctx (imp_syl (and_left _ _) (and_right _ _)) inside
  have useStep : Derives (.imp C (.imp (.lt v limit) (.imp p next))) :=
    imp_syl (imp_syl (and_left _ _) (and_left _ _)) step
  have P := imp_mp_ctx (imp_mp_ctx useStep lt) old
  have advance : Derives (.imp g (.imp I (I.subst x (.succ v)))) := by
    rw [isub]
    exact discharge_and (discharge_and P)
  exact object_induction x g I gfree start advance

#print axioms bounded
end TMLibPA.BoundedObjectInduction
