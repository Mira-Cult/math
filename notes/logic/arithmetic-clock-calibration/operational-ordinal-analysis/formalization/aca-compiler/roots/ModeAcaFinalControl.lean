import ModeAcaCompilerFinal
import ModeAcaFirstControl

/-! Literal closed Stock well-ordering proof, including an arithmetic
comprehension cut. This exercises the ACA0 endpoint rather than
supplying an already translated arithmetic derivation. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
namespace Subclock.FiniteType.Extract.FinalControl
open Subclock.Deduction Subclock.Deduction.Aca Z3Source
open Aperture.Bridge (PR)
open FirstControl (wk hyp inst allUse liftG z one v frontSucc exIntro eliminate)

def comparator : PR 2 := .zero
def goal : Fm := (failure (0 : Fin 1) (WOSource.cmp comparator)).val.raw
def total : Fm := (graphTotal (0 : Fin 1) (n:=0)).val.raw
def unique : Fm := (graphUnique (0 : Fin 1) (n:=0)).val.raw
def G : List Fm := [total,unique]
def xEx := inst total z
def yEx := inst total one
def G1 := FirstControl.exBody xEx :: liftG G
def yEx1 := yEx.lift .nat 0
def G2 := FirstControl.exBody yEx1 :: liftG G1

def cmpNeg : Pf :=
  let ax := PAAxiom.succNeZero.formula
  match ax with
  | .all .nat b =>
    let neq := b.subst .nat 0 z
    .cut ax (frontSucc neq (wk G2 (.pa .succNeZero)))
      (.allL .nat b z (hyp (neq::G2) neq))
  | _ => .botL

def underTwo : Pf :=
  let gx := inst goal z
  let gy := inst gx (v 1)
  let bodyPf := Pf.andR (hyp G2 (FirstControl.exBody xEx |>.lift .nat 0))
    (.andR (hyp G2 (FirstControl.exBody yEx1)) cmpNeg)
  exIntro goal z (exIntro gx (v 1) (exIntro gy (v 0) bodyPf))

def underOne : Pf := eliminate G1 goal yEx1 (allUse G1 total [one]) underTwo
def underZero : Pf := eliminate G goal xEx (allUse G total [z]) underOne
def bodyProof : Pf :=
  .impR (.ctrL (.andL2 total (.unfocusL 1 (.andL1 unique underZero))))
def conclusion := Aperture.Bridge.WO (Aperture.Formula.formula comparator)
def sourceBody := (WOSource.body comparator (0 : Fin 1)).val.raw
def sourceProof : Pf := .allR .real sourceBody ⟨[],[]⟩ bodyProof

#eval infer [0,1] underZero == some ⟨G,[goal]⟩
#eval infer [0,1] bodyProof == some ⟨[],[sourceBody]⟩
#eval infer Ctx.z2 sourceProof == some ⟨[],[conclusion]⟩
example : infer Ctx.z2 sourceProof=some ⟨[],[conclusion]⟩ := by decide

def compBody : Fm := Fm.eqN (.var 0) (.var 0)
def comp := compFormula .nat compBody
def submitted : Pf := .cut comp (frontSucc conclusion (.comp .nat compBody)) (.wkL comp sourceProof)
example : infer Ctx.z2 submitted=some ⟨[],[conclusion]⟩ := by decide
example : acaFlag submitted=true := by decide

theorem accepted : ACAInput comparator submitted :=
  ⟨(acaFlagSpec submitted).mp (by decide),by decide⟩

example : (compileACAComputedChecked comparator submitted).isSome=true :=
  (compileACAComputedChecked_spec ..).mpr accepted

#eval acaRecipeLevel comparator submitted accepted
def out := compileACARecipeComputed comparator submitted accepted
example : out.2.height≤out.1 := compileACARecipeComputed_bound _ _ _
-- The independent standard-fragment gate, not the more permissive
-- recipe-based admission, must also classify the higher test exactly.
def fixedSource := FirstControl.wrapInd FirstControl.sigTwoCollected.val.raw
example : packedGateFlag 1 0 2 fixedSource=true := by decide
example : packedGateFlag 0 0 2 fixedSource=false := by decide
example : (compilePackedChecked 1 FirstControl.comparator fixedSource).isSome=true :=
  (compilePackedChecked_spec ..).mpr ⟨(packedGateFlag_spec ..).mp (by decide),by decide⟩

#print axioms out
end Subclock.FiniteType.Extract.FinalControl
