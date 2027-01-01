import OrdinalAnalysisAdaptersPAClockReflection436.SourceAgreement
import OrdinalAnalysisAdaptersPASchematic436.GraphTermCross
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
def agreementContext (o e n:PR k):PR k:=
  two agreementFormula n (Aperture.Code.pair o e)
def agreementProjection (o e n i:PR k):PR k:=
  three agreementProject n (Aperture.Code.pair o e) i

theorem agreementContextValid (o e n:PR k)(v:Fin k→M)(he:VTerm (eval e v)):
    VForm (eval (agreementContext o e n) v) := by
  rw [agreementContext,twoE,pairE]
  exact agreementFormulaValid _ _ _ he

theorem agreementRowCross (o e i:PR k)(v:Fin k→M)(he:VTerm (eval e v)):
    at2 agreementRowFormula (eval i v) (pairN (eval o v) (eval e v))=
    eval (lookupGraph o i e (mkVar i)) v := by
  let w:=push (eval i v) (push (pairN (eval o v) (eval e v)) Fin.elim0)
  let ix:PR 2:=.proj 0
  let op:=one first (.proj (1:Fin 2))
  let ep:=one second (.proj (1:Fin 2))
  have hix:eval ix w=eval i v:=by rw [Equations.proj];rfl
  have ho:eval op w=eval o v:=by rw [oneE,Equations.proj,fE];exact fstPair _ _
  have heu:eval ep w=eval e v:=by rw [oneE,Equations.proj,gE];exact sndPair _ _
  change eval (lookupGraph op ix ep (mkVar ix)) w=_
  unfold lookupGraph
  apply graphTermCross
  · intro j;refine Fin.cases ?_ (fun _=>heu.symm ▸ he) j
    exact numeralAtValid _ _
  · intro j;refine Fin.cases (numeralAtValid _ _) (fun _=>he) j
  · exact validVar _ _
  · exact validVar _ _
  · intro j;refine Fin.cases ?_ (fun _=>heu) j
    simp only [Fin.cases_zero,numeralAt,oneE,hix]
  · simp only [mkVar,canonTE,oneE,Equations.proj]
    change canonTN (eval (var ix) w)=canonTN (eval (var i) v)
    unfold var
    rw [taggedModel,taggedModel,hix]
  · exact ho

theorem agreementProjectionValid (o e n i:PR k)(v:Fin k→M)
    (he:VTerm (eval e v))(hi:eval i v<ₚ eval n v):
    VProof (eval (agreementProjection o e n i) v)
      (eval (mkImp (agreementContext o e n) (lookupGraph o i e (mkVar i))) v) := by
  have h:=agreementProjectValid (eval o v) (eval e v) (eval n v) (eval i v) hi he
  rw [agreementRowCross o e i v he] at h
  unfold agreementProjection agreementContext
  rw [Aperture.PRA.Packed.Course.threeE,pairE]
  simp only [mkImp,canonFE,imp,binModel,rawModel,twoE,pairE,at2,Equations.proj] at h ⊢
  exact h
#print axioms agreementProjectionValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
