import TMLibPA.LineFormula
import TMLibPA.TraceQuotient

/-! Actual numbered arithmetic arm selection for the radix LineFormula
compiler. Field conventions are shared with the existing compiler, not
invented by a client or inferred from a finite run. -/
namespace TMLibPA.LineArmProof
open BeeperPA.Spec.PA BeeperPA.PAControls
open TMLibPA.TraceWitness TMLibPA.TraceInduction TMLibPA.TraceOrder TraceFinite
open TMLibPA.TraceRadixArithmetic TMLibPA.TraceQuotient TMLibPA.TraceArithmetic
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev qPre := Term.var 12
abbrev lPre := Term.var 13
abbrev rPre := Term.var 14
abbrev qPost := Term.var 16
abbrev lPost := Term.var 17
abbrev rPost := Term.var 18
abbrev qRad := Term.var 22
abbrev dRad := Term.var 23

def extractDispatch (step : PosForm) : PosForm :=
  match step with
  | .bEx _ _ (.bEx _ _ (.and _ (.bEx _ _ (.bEx _ _ (.and _ p))))) => p
  | _ => .bot

def shape (base : Term) (dispatch : PosForm) : PosForm :=
  .bEx 20 (.succ lPre) (.bEx 21 base (.and
    (.eq lPre (.add (.var 21) (.mul base (.var 20))))
    (.bEx 22 (.succ rPre) (.bEx 23 base (.and
      (.eq rPre (.add dRad (.mul base qRad))) dispatch)))))

def specialize (body : PosForm) (state glyph : Nat) : PosForm :=
  (body.subst 12 (.num state)).subst 23 (.num glyph)

def knownRight (base : Term) (state glyph : Nat) (tail : Term) : Form :=
  .and (.eq qPre (.num state)) (rawSplitEq rPre base (.num glyph) tail)

def rightEffect (base : Term) (next write : Nat) (tail : Term) : Form :=
  .and (.eq qPost (.num next))
    (.and (.eq lPost (.add (.num write) (.mul base lPre))) (.eq rPost tail))

structure RightCertificate (base tail : Term) (dispatch : PosForm) (state glyph next write : Nat) : Prop where
  scopedQ : SafeSubst 12 (.num state) dispatch.toForm
  scopedD : SafeSubst 23 (.num glyph) (dispatch.toForm.subst 12 (.num state))
  checkedQ : (effect (.eq qPost (.num next)) (specialize dispatch state glyph)).isSome = true
  checkedL : (effect (.eq lPost (.add (.num write) (.mul base lPre))) (specialize dispatch state glyph)).isSome = true
  checkedR : (effect (.eq rPost qRad) (specialize dispatch state glyph)).isSome = true
  q20 : 20 ∉ (Form.imp (knownRight base state glyph tail) (rightEffect base next write tail)).freeVars
  q21 : 21 ∉ (Form.imp (knownRight base state glyph tail) (rightEffect base next write tail)).freeVars
  q22 : 22 ∉ (Form.imp (knownRight base state glyph tail) (rightEffect base next write tail)).freeVars
  q23 : 23 ∉ (Form.imp (knownRight base state glyph tail) (rightEffect base next write tail)).freeVars

theorem openBound (x : Nat) (n : Term) (g h : Form) (p : PosForm)
    (fresh : x ∉ (Form.imp g h).freeVars)
    (proof : Derives (.imp (.and g (.lt (.var x) n)) (.imp p.toForm h))) :
    Derives (.imp g (.imp (.bEx x n p.toForm) h)) := by
  let t := Form.and (.lt (.var x) n) p.toForm
  let w := Form.and t g
  have bound : Derives (.imp w (.and g (.lt (.var x) n))) :=
    and_ctx (and_right _ _) (imp_syl (and_left _ _) (and_left _ _))
  have body : Derives (.imp w p.toForm) :=
    imp_syl (and_left _ _) (and_right _ _)
  exact imp_swap (ex_close x fresh (discharge_and (imp_mp_ctx (imp_syl bound proof) body)))

theorem ignoreBound (x : Nat) (n : Term) (g h : Form) (p : PosForm)
    (fresh : x ∉ (Form.imp g h).freeVars)
    (proof : Derives (.imp g (.imp p.toForm h))) :
    Derives (.imp g (.imp (.bEx x n p.toForm) h)) :=
  openBound x n g h p fresh (imp_syl (and_left _ _) proof)

theorem right_dispatch (base tail : Term) (dispatch : PosForm)
    (state glyph next write : Nat)
    (ok : RightCertificate base tail dispatch state glyph next write)
    (positive : Derives (.lt .zero base)) (glyphBound : Derives (.lt (.num glyph) base)) :
    Derives (.imp (knownRight base state glyph tail)
      (.imp (shape base dispatch).toForm (rightEffect base next write tail))) := by
  let known := knownRight base state glyph tail
  let exactOut := rightEffect base next write tail
  let rEq := rawSplitEq rPre base dRad qRad
  let ctx := Form.and (.and known (.lt dRad base)) (.and rEq dispatch.toForm)
  have g : Derives (.imp ctx known) := imp_syl (and_left _ _) (and_left _ _)
  have d : Derives (.imp ctx (.lt dRad base)) := imp_syl (and_left _ _) (and_right _ _)
  have source : Derives (.imp ctx rEq) := imp_syl (and_right _ _) (and_left _ _)
  have native : Derives (.imp ctx dispatch.toForm) := imp_syl (and_right _ _) (and_right _ _)
  have equal := imp_mp_ctx
    (imp_syl (and_ctx source (imp_syl g (and_right _ _))) (aligned _ _ _ _ _ _ positive))
    (and_ctx d (weaken _ glyphBound))
  have g1 := restrict dispatch.toForm 12 (.num state) ok.scopedQ
  have g2 := restrict (dispatch.toForm.subst 12 (.num state)) 23 (.num glyph) ok.scopedD
  have specialized : Derives (.imp ctx (specialize dispatch state glyph).toForm) := by
    simpa only [specialize,PosForm.toForm_subst] using
      (imp_mp_ctx (imp_syl (imp_syl equal (and_left _ _)) g2)
        (imp_mp_ctx (imp_syl (imp_syl g (and_left _ _)) g1) native))
  have qr : Derives (.imp ctx (.eq qPost (.num next))) :=
    imp_syl specialized (proved ok.checkedQ)
  have lr : Derives (.imp ctx (.eq lPost (.add (.num write) (.mul base lPre)))) :=
    imp_syl specialized (proved ok.checkedL)
  have rr : Derives (.imp ctx (.eq rPost tail)) :=
    imp_mp_ctx (imp_syl (imp_syl specialized (imp_syl (proved ok.checkedR) (eq_symm_imp _ _)))
      (equal_through _ _ _)) (imp_syl equal (and_right _ _))
  have inside : Derives (.imp (.and known (.lt dRad base)) (.imp (.and rEq dispatch.toForm) exactOut)) :=
    discharge_and (and_ctx qr (and_ctx lr rr))
  unfold shape
  apply ignoreBound 20 _ _ _ _ ok.q20
  apply ignoreBound 21 _ _ _ _ ok.q21
  have r : Derives (.imp known (.imp
      (PosForm.bEx 22 (.succ rPre) (.bEx 23 base (.and
        (.eq rPre (.add dRad (.mul base qRad))) dispatch))).toForm exactOut)) := by
    apply ignoreBound 22 _ _ _ _ ok.q22
    exact openBound 23 _ _ _ _ ok.q23 inside
  exact imp_syl r (TMLibPA.TraceInduction.preComp _ (and_right _ _))

end TMLibPA.LineArmProof
