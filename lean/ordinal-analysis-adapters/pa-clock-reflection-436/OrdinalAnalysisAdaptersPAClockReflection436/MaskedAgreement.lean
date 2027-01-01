import OrdinalAnalysisAdaptersPAClockReflection436.SourceAgreementRead
import OrdinalAnalysisAdaptersPASchematic436.TemplateFreeAbsence
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

/-- A generic syntactic support filter. The mask receives (index, data)
and a zero value omits that source variable. The generated conjunction
retains a trivial reflexivity row, preserving the exact row-index ABI. -/
def maskedRowFormula (mask:PR 2):PR 2:=
  let i:PR 2:=.proj 0
  let param:PR 2:=.proj 1
  let src:=one first param
  let data:=one second param
  chooseZero (two mask i data) (mkEq mkZero mkZero)
    (two agreementRowFormula i src)
def maskedRow (mask:PR 2):PR 2:=Aperture.Code.pair (maskedRowFormula mask) .zero
def maskedRows (mask:PR 2):PR 2:=rowTable (maskedRow mask)
def maskedFormula (mask:PR 2):PR 2:=
  one first (two rosterCompile (.proj 0) (Aperture.Code.pair .zero (two (maskedRows mask) (.proj 0) (.proj 1))))
def maskedProject (mask:PR 2):PR 3:=
  let n:PR 3:=.proj 0
  let param:PR 3:=.proj 1
  let i:PR 3:=.proj 2
  two rosterProject n (Aperture.Code.pair (Aperture.Code.pair .zero (two (maskedRows mask) n param))
    (sub (one pred n) i))
def maskParam (o e f:PR k):PR k:=Aperture.Code.pair (Aperture.Code.pair o e) f

theorem maskedRowRead (mask:PR 2)(o e f i:M):
    at2 (maskedRowFormula mask) i (pairN (pairN o e) f)=
      cond (at2 mask i f) (eval (mkEq mkZero mkZero : PR 1) (push Z Fin.elim0))
        (at2 agreementRowFormula i (pairN o e)) := by
  unfold maskedRowFormula at2
  rw [chooseE,twoE,Equations.proj,oneE,Equations.proj,gE]
  change cond (at2 mask i (G (pairN (pairN o e) f))) _ _=_
  rw [sndPair,twoE,Equations.proj,oneE,Equations.proj,fE]
  change cond (at2 mask i f) (eval (mkEq mkZero mkZero :PR 2) _) (at2 agreementRowFormula i (F (pairN (pairN o e) f)))=_
  rw [fstPair]
  simp only [mkEq,canonFE,eq,binModel,rawModel,mkZero,canonTE,taggedModel,Equations.zero,sndPair]
  simp only [zero,taggedModel,Equations.zero,at2]

theorem maskedRowValid (mask:PR 2)(o e f i:M)(he:VTerm e):
    VForm (at2 (maskedRowFormula mask) i (pairN (pairN o e) f)) := by
  rw [maskedRowRead]
  by_cases h:at2 mask i f=Z
  · rw [h,condZ];exact validEq _ _ _ (validZero _) (validZero _)
  · rw [condNZ h];exact agreementRowValid o e i he

theorem maskedRowField (mask:PR 2)(i a:M):
    F (at2 (maskedRow mask) i a)=at2 (maskedRowFormula mask) i a := by
  unfold maskedRow at2;rw [pairE,fstPair]

theorem maskedRowsValid (mask:PR 2)(o e f n:M)(he:VTerm e):
    ∀ j:M,j<ₚn→VForm (F (at2 wordGetDPR j (at2 (maskedRows mask) n (pairN (pairN o e) f)))) := by
  intro j hj
  unfold maskedRows
  rw [rowAt _ _ _ _ hj,maskedRowField]
  exact maskedRowValid mask o e f _ he

theorem maskedFormulaRead (mask:PR 2)(n a:M):
    at2 (maskedFormula mask) n a=rosterFormula Z (at2 (maskedRows mask) n a) n := by
  unfold maskedFormula at2
  rw [oneE,twoE,Equations.proj,pairE,Equations.zero,twoE,Equations.proj,Equations.proj,fE]
  rfl

theorem maskedFormulaValid (mask:PR 2)(o e f n:M)(he:VTerm e):
    VForm (at2 (maskedFormula mask) n (pairN (pairN o e) f)) := by
  rw [maskedFormulaRead]
  apply rosterFormulaValid
  exact maskedRowsValid mask o e f n he

theorem maskedProjectValid (mask:PR 2)(o e f n i:M)(hi:i<ₚn)(he:VTerm e)
    (hm:at2 mask i f≠Z):
    VProof (at3 (maskedProject mask) n (pairN (pairN o e) f) i)
      (at2 (mkImp (.proj 0) (.proj 1)) (at2 (maskedFormula mask) n (pairN (pairN o e) f))
        (at2 agreementRowFormula i (pairN o e))) := by
  have hh:=rosterProjectValid Z (at2 (maskedRows mask) n (pairN (pairN o e) f)) n (P n⊖ₚ i)
    (reverseIndex n i hi).1 (maskedRowsValid mask o e f n he)
  rw [←maskedFormulaRead] at hh
  unfold maskedRows at hh
  rw [rowAtReverse _ _ _ _ hi,maskedRowField,maskedRowRead,condNZ hm] at hh
  unfold maskedProject at3
  rw [twoE,Equations.proj,pairE,pairE,Equations.zero,twoE,Equations.proj,Equations.proj,subE,oneE,Equations.proj,Equations.proj]
  exact hh

def maskedContext (mask:PR 2)(o e n f:PR k):PR k:=
  two (maskedFormula mask) n (maskParam o e f)
def maskedProjection (mask:PR 2)(o e n f i:PR k):PR k:=
  three (maskedProject mask) n (maskParam o e f) i

theorem maskedContextValid (mask:PR 2)(o e n f:PR k)(v:Fin k→M)(he:VTerm (eval e v)):
    VForm (eval (maskedContext mask o e n f) v):=by
  rw [maskedContext,twoE,maskParam,pairE,pairE]
  exact maskedFormulaValid _ _ _ _ _ he
theorem maskedProjectionValid (mask:PR 2)(o e n f i:PR k)(v:Fin k→M)
    (he:VTerm (eval e v))(hi:eval i v<ₚeval n v)(hm:at2 mask (eval i v) (eval f v)≠Z):
    VProof (eval (maskedProjection mask o e n f i) v)
      (eval (mkImp (maskedContext mask o e n f) (lookupGraph o i e (mkVar i))) v) := by
  have h:=maskedProjectValid mask (eval o v) (eval e v) (eval f v) (eval n v) (eval i v) hi he hm
  rw [agreementRowCross o e i v he] at h
  unfold maskedProjection maskedContext maskParam
  rw [Aperture.PRA.Packed.Course.threeE,pairE,pairE]
  simp only [mkImp,canonFE,imp,binModel,rawModel,twoE,pairE,at2,Equations.proj] at h ⊢
  exact h

#print axioms maskedProjectionValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
