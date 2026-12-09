import TMLibPA.BetaGrowing

namespace TMLibPA.BetaGrowingProjection
open BeeperPA.Spec.PA BeeperPA.PAControls
open TMLibPA.CertifiedArithmetic TMLibPA.QuantifierBounds TMLibPA.RelationalLet
open TMLibPA.BetaWrite TMLibPA.BetaInverse TMLibPA.BetaSpecifier TMLibPA.BetaGrowing
set_option autoImplicit false

abbrev newSlot (i v : Term) := boundedSlot 21 B (betaM (.succ i) C) v
abbrev lenEq := Form.eq L (.succ oldLen)
def jointlyOld : Form :=
  .bAll 11 oldLen (.bEx 18 A (.and (oldSlot idx val) (newSlot idx val)))
def lastIssued : Form := newSlot oldLen nextVal
def reportBody : Form := .and jointlyOld lastIssued
def report : Form := .ex 3 (.ex 2 reportBody)

def succCancel (a b : Term) :=
  Form.imp (.lt (.succ a) (.succ b)) (.lt a b)

theorem succ_lt_cancel (a b : Term) : Derives (succCancel a b) := by
  let v := freshVar a.vars
  have hf : v∉a.vars := freshVar_not_mem _
  let F := succCancel a
  refine by_substitution_induction v F ?_ ?_ ?_ ?_ b
  · intro s
    simp [F,succCancel,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ hf]
  · intro s
    exact ⟨trivial,trivial⟩
  · exact imp_syl (iff_mp (.ltSucc (.succ a) .zero))
      (or_elim (.mp (ex_falso _ _) (.ltZero _)) (.mp (ex_falso _ _) (.pa1 _)))
  · let old := Term.var v
    let G := F old
    let H := Form.and G (.lt (.succ a) (.succ (.succ old)))
    have read : Derives (.imp H (.or (.lt (.succ a) (.succ old)) (.eq (.succ a) (.succ old)))) :=
      imp_syl (and_right _ _) (iff_mp (.ltSucc _ _))
    have l : Derives (.imp H (.imp (.lt (.succ a) (.succ old)) (.lt a (.succ old)))) :=
      imp_syl (and_left _ _) (postComp _ (lt_extend _ _))
    have r : Derives (.imp H (.imp (.eq (.succ a) (.succ old)) (.lt a (.succ old)))) :=
      weaken _ (imp_syl (.pa2 _ _) (imp_syl (or_inr_imp _ _) (iff_mpr (.ltSucc _ _))))
    exact discharge_and (or_ctx read l r)

theorem lt_irreflexive (t : Term) : Derives (.neg (.lt t t)) := by
  let F (t : Term) := Form.neg (.lt t t)
  exact by_substitution_induction 30 F
    (fun t => by simp [F,Form.subst,Term.subst]) (fun _ => trivial)
    (.ltZero .zero) (contrapos (succ_lt_cancel _ _)) t

theorem len_increases : Derives (.imp lenEq (.lt oldLen L)) := by
  have mv : Derives (.imp (.eq (.succ oldLen) L)
      (.imp (.lt oldLen (.succ oldLen)) (.lt oldLen L))) :=
    .eqSubst 28 (.succ oldLen) L (.lt oldLen (.var 28)) trivial trivial
  exact imp_mp_ctx (imp_syl (eq_symm_imp _ _) mv) (weaken _ (lt_succ_self _))

theorem readOldCase :
    Derives (.imp (.lt idx oldLen) (.imp extension (oldSlot idx val))) := by
  have mv : Derives (.imp (.eq oldLen idx) (.imp (.lt idx oldLen) (.lt idx idx))) :=
    .eqSubst 28 oldLen idx (.lt idx (.var 28)) trivial trivial
  have left : Derives (.imp keepCase (.imp (.lt idx oldLen) (oldSlot idx val))) :=
    imp_syl (and_right _ _) (.k1 _ _)
  have bad : Derives (.imp appendCase (.imp (.lt idx oldLen) (.lt idx idx))) :=
    imp_syl (imp_syl (and_left _ _) (eq_symm_imp _ _)) mv
  have right : Derives (.imp appendCase (.imp (.lt idx oldLen) (oldSlot idx val))) :=
    imp_syl bad (postComp _ (.mp (ex_falso _ _) (lt_irreflexive idx)))
  exact imp_swap (or_elim left right)

theorem readNewCase :
    Derives (.imp (extension.subst 11 oldLen) (.eq val nextVal)) :=
  or_elim
    (imp_syl (and_left _ _) (.mp (ex_falso _ _) (lt_irreflexive oldLen)))
    (and_right _ _)

theorem inspectOld :
    Derives (.imp (.and lenEq (chart extension L B)) jointlyOld) := by
  let Ctx := Form.and lenEq (chart extension L B)
  let G := Form.and Ctx (.lt idx oldLen)
  let W := Form.and (.lt val A) (rowBody extension idx B)
  let H := Form.and G W
  let P := Form.and (oldSlot idx val) (newSlot idx val)
  let goal := Form.bEx 18 A P
  have cut0 : Derives (.imp G (.lt idx L)) :=
    imp_mp_ctx (imp_syl (and_right _ _) (ltTrans _ _ _))
      (imp_syl (imp_syl (and_left _ _) (and_left _ _)) len_increases)
  have atI : Derives (.imp (chart extension L B) (.imp (.lt idx L) (.ex 18 W))) := by
    let f := Form.imp (.lt idx L) (.ex 18 W)
    have d := Derives.allElim 11 idx f (safeSubst_var_self _ _)
    rwa [form_subst_var_self] at d
  have opened : Derives (.imp G (.ex 18 W)) :=
    imp_mp_ctx (imp_syl (imp_syl (and_left _ _) (and_right _ _)) atI) cut0
  have draw : Derives (.imp H extension) :=
    imp_syl (imp_syl (and_right _ _) (and_right _ _)) (and_left _ _)
  have rv : Derives (.imp H (oldSlot idx val)) :=
    imp_mp_ctx (imp_syl (imp_syl (and_left _ _) (and_right _ _)) readOldCase) draw
  have nw : Derives (.imp H (newSlot idx val)) :=
    imp_syl (imp_syl (and_right _ _) (and_right _ _)) (and_right _ _)
  have intro := ex_enter 18 val (.and (.lt val A) P) (safeSubst_var_self _ _)
  rw [form_subst_var_self] at intro
  have good : Derives (.imp H goal) :=
    imp_syl (and_context (imp_syl (and_right _ _) (and_left _ _)) (and_context rv nw)) intro
  have use : Derives (.imp (.ex 18 W) (.imp G goal)) :=
    from_exists 18 (by decide) (imp_swap (discharge_and good))
  exact to_context_all 11 (by decide)
    (discharge_and (imp_mp_ctx (imp_syl opened use) (imp_id G)))

theorem inspectNew :
    Derives (.imp (.and lenEq (chart extension L B)) lastIssued) := by
  let G := Form.and lenEq (chart extension L B)
  let W := Form.and (.lt val A) (.and (extension.subst 11 oldLen) (newSlot oldLen val))
  let H := Form.and G W
  have reached : Derives (.imp G (.lt oldLen L)) := imp_syl (and_left _ _) len_increases
  have read : Derives (.imp (chart extension L B) (.imp (.lt oldLen L) (.ex 18 W))) :=
    Derives.allElim 11 oldLen (.imp (.lt idx L) (cell extension idx B))
      ((safeCheck_exact _ _ _).mp (by decide))
  have pub : Derives (.imp G (.ex 18 W)) := imp_mp_ctx (imp_syl (and_right _ _) read) reached
  have eqVal : Derives (.imp H (.eq val nextVal)) :=
    imp_syl (imp_syl (imp_syl (and_right _ _) (and_right _ _)) (and_left _ _)) readNewCase
  have gotVal : Derives (.imp H (newSlot oldLen val)) :=
    imp_syl (imp_syl (and_right _ _) (and_right _ _)) (and_right _ _)
  have shift : Derives (.imp (.eq val nextVal) (.imp (newSlot oldLen val) lastIssued)) :=
    Derives.eqSubst 28 val nextVal (newSlot oldLen (.var 28))
      ((safeCheck_exact _ _ _).mp (by decide)) ((safeCheck_exact _ _ _).mp (by decide))
  have good : Derives (.imp H lastIssued) := imp_mp_ctx (imp_syl eqVal shift) gotVal
  have use : Derives (.imp (.ex 18 W) (.imp G lastIssued)) :=
    from_exists 18 (by decide) (imp_swap (discharge_and good))
  exact imp_mp_ctx (imp_syl pub use) (imp_id G)

theorem bank_reports : Derives (.imp lenEq (.imp (bank extension) report)) :=
  exists_ctx 3 (by decide) (exists_ctx 2 (by decide)
    (discharge_and (and_context inspectOld inspectNew)))

theorem growingAppend_reports : Derives (.imp input report) :=
  imp_mp_ctx (imp_syl (imp_syl (imp_syl (and_left _ _) (and_left _ _)) (and_left _ _))
    bank_reports) growingAppend

theorem growingAppend_reportsAt (v : Term) (h : SafeSubst 27 v (.imp input report)) :
    Derives ((Form.imp input report).subst 27 v) :=
  .mp (.allElim 27 v _ h) (.gen 27 growingAppend_reports)

/-- Independent real computed next slot, not an uninterpreted numeral. -/
def affineWitness : Term := .add (.var 30) (.mul (.num 7) (.var 31))
theorem actualAffineAppend :
    Derives ((Form.imp input report).subst 27 affineWitness) :=
  growingAppend_reportsAt affineWitness ((safeCheck_exact _ _ _).mp (by decide))

#print axioms growingAppend_reports
#print axioms actualAffineAppend
end TMLibPA.BetaGrowingProjection
