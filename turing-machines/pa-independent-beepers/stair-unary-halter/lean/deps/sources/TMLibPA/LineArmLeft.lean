import TMLibPA.LineArmProof

namespace TMLibPA.LineArmLeft
open BeeperPA.Spec.PA BeeperPA.PAControls
open TMLibPA.TraceWitness TMLibPA.TraceInduction TMLibPA.TraceOrder
open TMLibPA.TraceFinite TMLibPA.TraceRadixArithmetic TMLibPA.TraceQuotient
open TMLibPA.LineArmProof TMLibPA.TraceArithmetic
set_option autoImplicit false
set_option maxHeartbeats 5000000

abbrev lRad := Term.var 20
abbrev lDig := Term.var 21

def known (base : Term) (state leftDigit rightDigit : Nat) (leftTail rightTail : Term) : Form :=
  .and (knownRight base state rightDigit rightTail)
    (rawSplitEq lPre base (.num leftDigit) leftTail)

def expected (base : Term) (next leftDigit write : Nat) (leftTail rightTail : Term) : Form :=
  .and (.eq qPost (.num next)) (.and (.eq lPost leftTail)
    (.eq rPost (.add (.num leftDigit) (.mul base (.add (.num write) (.mul base rightTail))))))

def storedRight (base : Term) (write : Nat) : Term :=
  .add lDig (.mul base (.add (.num write) (.mul base qRad)))

structure Certificate (base leftTail rightTail : Term) (d : PosForm)
    (state leftDigit rightDigit next write : Nat) : Prop where
  safeQ : SafeSubst 12 (.num state) d.toForm
  safeR : SafeSubst 23 (.num rightDigit) (d.toForm.subst 12 (.num state))
  checkQ : (effect (.eq qPost (.num next)) (specialize d state rightDigit)).isSome = true
  checkL : (effect (.eq lPost lRad) (specialize d state rightDigit)).isSome = true
  checkR : (effect (.eq rPost (storedRight base write)) (specialize d state rightDigit)).isSome = true
  f20 : 20 ∉ (Form.imp (known base state leftDigit rightDigit leftTail rightTail)
    (expected base next leftDigit write leftTail rightTail)).freeVars
  f21 : 21 ∉ (Form.imp (Form.and (known base state leftDigit rightDigit leftTail rightTail)
    (.lt lRad (.succ lPre))) (expected base next leftDigit write leftTail rightTail)).freeVars
  f22 : 22 ∉ (Form.imp
    (.and (.and (.and (known base state leftDigit rightDigit leftTail rightTail)
      (.lt lRad (.succ lPre))) (.lt lDig base)) (rawSplitEq lPre base lDig lRad))
    (expected base next leftDigit write leftTail rightTail)).freeVars
  f23 : 23 ∉ (Form.imp
    (.and (.and (.and (known base state leftDigit rightDigit leftTail rightTail)
      (.lt lRad (.succ lPre))) (.lt lDig base)) (rawSplitEq lPre base lDig lRad))
    (expected base next leftDigit write leftTail rightTail)).freeVars
  subLeft : SafeSubst 21 (.num leftDigit) (Form.eq rPost (storedRight base write))
  subRight : SafeSubst 22 rightTail ((Form.eq rPost (storedRight base write)).subst 21 (.num leftDigit))
  after : ((Form.eq rPost (storedRight base write)).subst 21 (.num leftDigit)).subst 22 rightTail =
    .eq rPost (.add (.num leftDigit) (.mul base (.add (.num write) (.mul base rightTail))))

/-- Checked left-moving analogue. Unlike a right arm, it requires
both directional numeric split operands from the certified row. -/
theorem left_dispatch (base leftTail rightTail : Term) (d : PosForm)
    (state leftDigit rightDigit next write : Nat)
    (ok : Certificate base leftTail rightTail d state leftDigit rightDigit next write)
    (positive : Derives (.lt .zero base))
    (lr : Derives (.lt (.num leftDigit) base)) (rr : Derives (.lt (.num rightDigit) base)) :
    Derives (.imp (known base state leftDigit rightDigit leftTail rightTail)
      (.imp (shape base d).toForm (expected base next leftDigit write leftTail rightTail))) := by
  let k := known base state leftDigit rightDigit leftTail rightTail
  let out := expected base next leftDigit write leftTail rightTail
  let leftEq := rawSplitEq lPre base lDig lRad
  let rightEq := rawSplitEq rPre base dRad qRad
  let s := Form.and (.and (.and k (.lt lRad (.succ lPre))) (.lt lDig base)) leftEq
  let ctx := Form.and (.and s (.lt dRad base)) (.and rightEq d.toForm)
  have leftSide : Derives (.imp ctx s) := imp_syl (and_left _ _) (and_left _ _)
  have premises : Derives (.imp ctx k) :=
    imp_syl (imp_syl (imp_syl leftSide (and_left _ _)) (and_left _ _)) (and_left _ _)
  have haveL : Derives (.imp ctx (rawSplitEq lPre base (.num leftDigit) leftTail)) :=
    imp_syl premises (and_right _ _)
  have haveR : Derives (.imp ctx (rawSplitEq rPre base (.num rightDigit) rightTail)) :=
    imp_syl (imp_syl premises (and_left _ _)) (and_right _ _)
  have legL : Derives (.imp ctx leftEq) := imp_syl leftSide (and_right _ _)
  have legR : Derives (.imp ctx rightEq) := imp_syl (and_right _ _) (and_left _ _)
  have lessL : Derives (.imp ctx (.lt lDig base)) :=
    imp_syl (imp_syl leftSide (and_left _ _)) (and_right _ _)
  have lessR : Derives (.imp ctx (.lt dRad base)) := imp_syl (and_left _ _) (and_right _ _)
  have leftKnown := imp_mp_ctx (imp_syl (and_ctx legL haveL) (aligned _ _ _ _ _ _ positive))
    (and_ctx lessL (weaken _ lr))
  have rightKnown := imp_mp_ctx (imp_syl (and_ctx legR haveR) (aligned _ _ _ _ _ _ positive))
    (and_ctx lessR (weaken _ rr))
  have native : Derives (.imp ctx d.toForm) := imp_syl (and_right _ _) (and_right _ _)
  have stateKnown : Derives (.imp ctx (.eq qPre (.num state))) :=
    imp_syl (imp_syl premises (and_left _ _)) (and_left _ _)
  have ready : Derives (.imp ctx (specialize d state rightDigit).toForm) := by
    simpa only [specialize,PosForm.toForm_subst] using
      (imp_mp_ctx (imp_syl (imp_syl rightKnown (and_left _ _)) (restrict _ 23 _ ok.safeR))
        (imp_mp_ctx (imp_syl stateKnown (restrict _ 12 _ ok.safeQ)) native))
  have q : Derives (.imp ctx (.eq qPost (.num next))) := imp_syl ready (proved ok.checkQ)
  have l : Derives (.imp ctx (.eq lPost leftTail)) :=
    imp_mp_ctx (imp_syl (imp_syl ready (imp_syl (proved ok.checkL) (eq_symm_imp _ _)))
      (equal_through _ _ _)) (imp_syl leftKnown (and_right _ _))
  have r := imp_syl ready (proved ok.checkR)
  have updateL := restrict (Form.eq rPost (storedRight base write)) 21 (.num leftDigit) ok.subLeft
  have updateR := restrict ((Form.eq rPost (storedRight base write)).subst 21 (.num leftDigit)) 22 rightTail ok.subRight
  rw [ok.after] at updateR
  have newR := imp_mp_ctx (imp_syl (imp_syl rightKnown (and_right _ _)) updateR)
    (imp_mp_ctx (imp_syl (imp_syl leftKnown (and_left _ _)) updateL) r)
  have inside : Derives (.imp (.and s (.lt dRad base)) (.imp (.and rightEq d.toForm) out)) :=
    discharge_and (and_ctx q (and_ctx l newR))
  unfold shape
  apply openBound 20 _ _ _ _ ok.f20
  apply openBound 21 _ _ _ _ ok.f21
  let u := Form.and (.and k (.lt lRad (.succ lPre))) (.lt lDig base)
  have sub : Derives (.imp s (.imp (PosForm.bEx 22 (.succ rPre) (.bEx 23 base
      (.and (.eq rPre (.add dRad (.mul base qRad))) d))).toForm out)) := by
    apply ignoreBound 22 (.succ rPre) _ _ _ ok.f22
    exact openBound 23 _ _ _ _ ok.f23 inside
  have body : Derives (.imp u (.imp (.and leftEq (PosForm.bEx 22 (.succ rPre) (.bEx 23 base
      (.and (.eq rPre (.add dRad (.mul base qRad))) d))).toForm) out)) := by
    apply discharge_and
    exact imp_mp_ctx (imp_syl (and_ctx (and_left _ _) (imp_syl (and_right _ _) (and_left _ _))) sub)
      (imp_syl (and_right _ _) (and_right _ _))
  exact body

end TMLibPA.LineArmLeft
