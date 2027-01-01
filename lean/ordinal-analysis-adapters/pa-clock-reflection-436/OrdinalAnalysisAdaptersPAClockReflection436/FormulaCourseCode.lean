import OrdinalAnalysisAdaptersPAClockReflection436.MaskedAllSource
import OrdinalAnalysisAdaptersPAClockReflection436.MaskedBinarySource
import OrdinalAnalysisAdaptersPAClockReflection436.MaskedAtomSource
import OrdinalAnalysisAdaptersPAClockReflection436.SyntaxRootProjection
import OrdinalAnalysisAdaptersPAClockReflection436.SourceReceiptBounds
import OrdinalAnalysisAdaptersPAClockReflection436.FormulaTargetCross
import PRALogic.ModelAutomation.ParametricRow
import OrdinalAnalysisAdaptersPAModel436.StrongQFModel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Course.ParamRow Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open Aperture.Graded.ArrowFloor.Candidate (args3)
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

/-- One reusable static roster of actual source-law certificates and
primitive-recursive graph-proof compilers. Binary and existential
branches reuse the bounded-all term, syntax and update data. -/
structure FormulaSourceData where
  allData:AllSourceData
  exCtor:GraphProofData exCtorPR
  exLaw:Nat
  atomCtor:(l s:Bool)→GraphProofData (atomCtorPR l s)
  atomBridge:Bool→Bool→Nat
  atomLaw:Bool→Bool→Nat
  binaryCtor:(d:Bool)→GraphProofData (binCtorPR d)
  binaryLaw:Bool→Bool→Nat

def FormulaSourceData.existsData (d:FormulaSourceData):ExistsSourceData:=
  ⟨d.allData.update,d.exCtor,d.allData.total,d.exLaw⟩

def FormulaSourceData.Valid (d:FormulaSourceData):Prop:=
  d.allData.Valid ∧ d.existsData.Valid ∧
  (∀l s,(d.atomCtor l s).Valid ∧ test checkedPR (d.atomBridge l s) (encodeFormula (atomGraphBridgeLaw l s))=1 ∧
    test checkedPR (d.atomLaw l s) (encodeFormula (positionalLaw (atomDirectBody l s)))=1) ∧
  (∀b,(d.binaryCtor b).Valid ∧ ∀s,test checkedPR (d.binaryLaw b s) (encodeFormula (positionalLaw (binaryDirectBody b s)))=1)

def FormulaSourceData.Bounded (d:FormulaSourceData)(o:M):Prop:=
  d.allData.Bounded o ∧ d.existsData.Bounded o ∧
  (∀l s,(d.atomCtor l s).Bounded o ∧ lit (formCode (atomGraphBridgeLaw l s))<ₚo ∧
    lit (formCode (positionalLaw (atomDirectBody l s)))<ₚo) ∧
  (∀b,(d.binaryCtor b).Bounded o ∧ ∀s,lit (formCode (positionalLaw (binaryDirectBody b s)))<ₚo)

def formulaParameter (o n a y:PR k):PR k:=Aperture.Code.pair (Aperture.Code.pair o n) (Aperture.Code.pair a y)
def formulaO (p:PR k):PR k:=one first (one first p)
def formulaN (p:PR k):PR k:=one second (one first p)
def formulaA (p:PR k):PR k:=one first (one second p)
def formulaY (p:PR k):PR k:=one second (one second p)
def formAt (r:PR k):PR k:=one (form I) r
def formPayload:PR 3:=one (payload I) pI
def formTag:PR 3:=one (tag I) pI
def formLeft:PR 3:=one first formPayload
def formRight:PR 3:=one second formPayload
def formExChild:PR 3:=one second formRight
def formAllBound:PR 3:=one first formRight
def formAllChild:PR 3:=one first (one second formRight)

/-- Actual source proof branch, driven only by the literal accepted
receipt tag and fields. Every recursion calls the identical prior-row
proof course, not new source proof search. -/
def atomFormulaBranch (d:FormulaSourceData)(l s:Bool):PR 3:=
  maskedAtomProof d.allData.terms l s (d.atomCtor l s) d.allData.height (d.atomBridge l s) (d.atomLaw l s)
    (formulaO pParam) (mkVar (formulaA pParam)) (formulaN pParam) formLeft formRight

def binaryFormulaBranch (d:FormulaSourceData)(b:Bool):PR 3:=
  maskedBinaryProof b (d.binaryCtor b) d.allData.syntaxData d.allData.syntaxCert (d.binaryLaw b)
    (formulaO pParam) (mkVar (formulaA pParam)) (formulaN pParam) (formAt formLeft) (formAt formRight)
    (one syntaxRootPR formLeft) (one syntaxRootPR formRight) (pLook formLeft) (pLook formRight)

def existsFormulaBranch (d:FormulaSourceData):PR 3:=
  maskedExistsProof d.existsData (formulaO pParam) (formulaN pParam) formLeft (formAt formExChild)
    (formulaA pParam) (formulaY pParam) (pLook formExChild)

def allFormulaBranch (d:FormulaSourceData):PR 3:=
  maskedAllProof d.allData (formulaO pParam) (formulaN pParam) formLeft formAllBound (formAt formAllChild)
    (formulaA pParam) (formulaY pParam) (one syntaxRootPR formAllChild) (pLook formAllChild)

def FormulaSourceData.step (d:FormulaSourceData):PR 3:=
  eqIf formTag (constant 0) (atomFormulaBranch d false false)
    (eqIf formTag (constant 1) (atomFormulaBranch d true false)
      (eqIf formTag (constant 2) (atomFormulaBranch d false true)
        (eqIf formTag (constant 3) (atomFormulaBranch d true true)
          (eqIf formTag (constant 4) (binaryFormulaBranch d false)
            (eqIf formTag (constant 5) (binaryFormulaBranch d true)
              (eqIf formTag (constant 6) (existsFormulaBranch d) (allFormulaBranch d)))))))

def FormulaSourceData.course (d:FormulaSourceData):PR 2:=paramCoursePR d.step

def formulaCourseTarget:PR 2:=
  maskedFormulaGoal (formulaO (.proj 1)) (formAt (.proj 0)) (mkVar (formulaA (.proj 1))) (formulaN (.proj 1))

def formulaCourseProof (d:FormulaSourceData)(o n a y r:PR k):PR k:=two d.course r (formulaParameter o n a y)

theorem formulaCourseFieldRead (d:FormulaSourceData)(o n a y r:M):
    let param:=pairN (pairN o n) (pairN a y)
    let v:=pRow d.step r param
    eval (formulaO pParam) v=o ∧ eval (formulaN pParam) v=n ∧
      eval (formulaA pParam) v=a ∧ eval (formulaY pParam) v=y ∧ eval pI v=r:=by
  simp only [formulaO,formulaN,formulaA,formulaY,oneE,rowParam,rowI,fE,gE,fstPair,sndPair,true_and]

theorem formPayloadRead (d:FormulaSourceData)(r param:M):
    eval formPayload (pRow d.step r param)=at1 (payload I) r:=by unfold formPayload;rw [oneE,rowI]
theorem formTagRead (d:FormulaSourceData)(r param:M):
    eval formTag (pRow d.step r param)=at1 (tag I) r:=by unfold formTag;rw [oneE,rowI]
theorem formLeftRead (d:FormulaSourceData)(r param:M):
    eval formLeft (pRow d.step r param)=Aperture.PRA.Packed.F (at1 (payload I) r):=by unfold formLeft;rw [oneE,formPayloadRead,fE]
theorem formRightRead (d:FormulaSourceData)(r param:M):
    eval formRight (pRow d.step r param)=Aperture.PRA.Packed.G (at1 (payload I) r):=by unfold formRight;rw [oneE,formPayloadRead,gE]

theorem formAtRead (r:PR k)(v:Fin k→M):
    eval (formAt r) v=at1 (form I) (eval r v):=by unfold formAt;rw [oneE]

private theorem tagLitEq (a b:Nat):((lit a:M)=lit b)↔a=b:=⟨litInjective _ _,fun h=>congrArg lit h⟩
attribute [local irreducible] atomFormulaBranch binaryFormulaBranch existsFormulaBranch allFormulaBranch formTag
set_option linter.unusedSimpArgs false in
theorem stepAtomRead (d:FormulaSourceData)(v:Fin 3→M)(l s:Bool)(h:eval formTag v=lit (atomTag l s)):
    eval d.step v=eval (atomFormulaBranch d l s) v:=by
  unfold FormulaSourceData.step
  cases l <;> cases s <;> simp [eqIfE',constE,h,atomTag,tagLitEq]
set_option linter.unusedSimpArgs false in
theorem stepBinaryRead (d:FormulaSourceData)(v:Fin 3→M)(b:Bool)(h:eval formTag v=lit (if b then 5 else 4)):
    eval d.step v=eval (binaryFormulaBranch d b) v:=by
  unfold FormulaSourceData.step
  cases b <;> simp [eqIfE',constE,h,tagLitEq]
set_option linter.unusedSimpArgs false in
theorem stepExistsRead (d:FormulaSourceData)(v:Fin 3→M)(h:eval formTag v=lit 6):
    eval d.step v=eval (existsFormulaBranch d) v:=by
  unfold FormulaSourceData.step
  simp [eqIfE',constE,h,tagLitEq]
set_option linter.unusedSimpArgs false in
theorem stepAllRead (d:FormulaSourceData)(v:Fin 3→M)(h:eval formTag v=lit 7):
    eval d.step v=eval (allFormulaBranch d) v:=by
  unfold FormulaSourceData.step
  simp [eqIfE',constE,h,tagLitEq]
#print axioms stepAllRead
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
