import TMLibPA.BetaSpecifier

namespace TMLibPA.BetaGrowing
open BeeperPA.Spec.PA BeeperPA.PAControls
open TMLibPA.CertifiedArithmetic TMLibPA.QuantifierBounds TMLibPA.BetaWrite TMLibPA.BetaSpecifier
open TMLibPA.BetaInverse TMLibPA.RelationalLet
set_option autoImplicit false

/-- The caller controls old length, true old numerator/coefficient,
old value bound, and exact next authored value. The next bank may
have a different coefficient and uses fresh output variables 2,3. -/
abbrev oldLen := Term.var 7
abbrev oldCap := Term.var 24
abbrev oldB := Term.var 25
abbrev oldC := Term.var 26
abbrev nextVal := Term.var 27

def oldSlot (i v : Term) : Form := boundedSlot 21 oldB (betaM (.succ i) oldC) v
def oldChart : Form := .bAll 11 oldLen (.bEx 18 oldCap (oldSlot idx val))
def keepCase : Form := .and (.lt idx oldLen) (oldSlot idx val)
def appendCase : Form := .and (.eq idx oldLen) (.eq val nextVal)
def extension : Form := .or keepCase appendCase
def oldFrame : Form := .and (.eq L (.succ oldLen)) (lex oldCap A)
def input : Form := .and (.and oldFrame oldChart) (.lt nextVal A)

theorem extension_scoped : WellScoped extension :=
  ⟨by decide,by decide,by decide,by decide,
    (safeCheck_exact _ _ _).mp (by decide),
    (safeCheck_exact _ _ _).mp (by decide),
    (safeCheck_exact _ _ _).mp (by decide)⟩

def entry : Form := .bEx 18 A extension

theorem stage_split :
    Derives (.imp (.eq L (.succ oldLen))
      (.imp (.lt idx L) (.or (.lt idx oldLen) (.eq idx oldLen)))) :=
  let mv : Derives (.imp (.eq L (.succ oldLen)) (.imp (.lt idx L) (.lt idx (.succ oldLen)))) :=
    .eqSubst 28 L (.succ oldLen) (.lt idx (.var 28)) trivial trivial
  imp_syl mv (postComp _ (iff_mp (.ltSucc idx oldLen)))

theorem fromOld : Derives (.imp input (.imp (.lt idx oldLen) entry)) := by
  let G := Form.and input (.lt idx oldLen)
  let W := Form.and (.lt val oldCap) (oldSlot idx val)
  let H := Form.and G W
  have bound : Derives (.imp H (lex oldCap A)) :=
    imp_syl (imp_syl (imp_syl (imp_syl (and_left _ _) (and_left _ _)) (and_left _ _)) (and_left _ _)) (and_right _ _)
  have held : Derives (.imp H (.lt val oldCap)) := imp_syl (and_right _ _) (and_left _ _)
  have wid := imp_mp_ctx (imp_syl held (lt_le_trans val oldCap A)) bound
  have hp : Derives (.imp H keepCase) :=
    and_context (imp_syl (and_left _ _) (and_right _ _)) (imp_syl (and_right _ _) (and_right _ _))
  have tag : Derives (.imp H extension) := imp_syl hp (or_inl_imp _ _)
  have intro := ex_enter 18 val (Form.and (.lt val A) extension) (safeSubst_var_self _ _)
  rw [form_subst_var_self] at intro
  have focus : Derives (.imp G (.imp W entry)) := discharge_and (imp_syl (and_context wid tag) intro)
  have fromChart : Derives (.imp G (.imp (.ex 18 W) entry)) := by
    apply imp_swap (from_exists 18 ?_ (imp_swap focus))
    decide
  have old : Derives (.imp G oldChart) :=
    imp_syl (imp_syl (and_left _ _) (and_left _ _)) (and_right _ _)
  have use : Derives (.imp oldChart (.imp (.lt idx oldLen) (.ex 18 W))) := by
    let p := Form.imp (.lt idx oldLen) (.ex 18 W)
    have HH := Derives.allElim 11 idx p (safeSubst_var_self _ _)
    rwa [form_subst_var_self] at HH
  exact discharge_and (imp_mp_ctx fromChart
    (imp_mp_ctx (imp_syl old use) (and_right _ _)))

theorem fromNew : Derives (.imp input (.imp (.eq idx oldLen) entry)) := by
  let G := Form.and input (.eq idx oldLen)
  have H := ex_enter 18 nextVal (.and (.lt val A) extension)
    ((safeCheck_exact _ _ _).mp (by decide))
  have newEq : Derives (.imp G (.and (.eq idx oldLen) (.eq nextVal nextVal))) :=
    and_context (and_right _ _) (weaken _ (.eqRefl _))
  have emit : Derives (.imp G (extension.subst 18 nextVal)) :=
    imp_syl newEq (or_inr_imp _ _)
  exact discharge_and (imp_syl
    (and_context (imp_syl (and_left _ _) (and_right _ _)) emit) H)

theorem build_spec : Derives (.imp input (spec extension)) := by
  let G := Form.and input (.lt idx L)
  have frame : Derives (.imp G (.eq L (.succ oldLen))) :=
    imp_syl (imp_syl (imp_syl (and_left _ _) (and_left _ _)) (and_left _ _)) (and_left _ _)
  have cases0 : Derives (.imp G (.or (.lt idx oldLen) (.eq idx oldLen))) :=
    imp_mp_ctx (imp_syl frame stage_split) (and_right _ _)
  have after : Derives (.imp (.or (.lt idx oldLen) (.eq idx oldLen)) (.imp input entry)) :=
    or_elim (imp_swap fromOld) (imp_swap fromNew)
  have result : Derives (.imp G entry) := imp_mp_ctx (imp_syl cases0 after) (and_left _ _)
  exact to_context_all 11 (by decide) (discharge_and result)

theorem growingAppend : Derives (.imp input (bank extension)) :=
  imp_syl build_spec (arbitrary_bounded_bank extension extension_scoped)

theorem growingAppendAt (v : Term) (h : SafeSubst 27 v (.imp input (bank extension))) :
    Derives ((Form.imp input (bank extension)).subst 27 v) :=
  .mp (.allElim 27 v _ h) (.gen 27 growingAppend)

#print axioms growingAppendAt
#print axioms growingAppend
end TMLibPA.BetaGrowing
