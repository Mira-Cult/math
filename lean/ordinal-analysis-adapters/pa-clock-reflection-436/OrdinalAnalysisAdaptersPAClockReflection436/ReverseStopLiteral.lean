import OrdinalAnalysisAdaptersPAClockReflection436.ReceiptGraphBody
import OrdinalAnalysisAdaptersPAClockReflection436.LiteralDiagonal
import PRALogic.Completeness

/-! Actual reverse reflection receipt-to-clock readback in literal PRA.
The source witness variable itself is the stopping time. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
namespace OrdinalAnalysis.PAReflection.Reverse
open Aperture.PRA Aperture.PRA.Object Aperture.PRA.Packed Aperture.PRA.Packed.WordIndex
open Aperture.Bridge Aperture.Code
open Aperture.PRA.LiteralDiagonal (remainingPR)
open PALogic.Spec.PA PALogic.PRRepresentation
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open PALogic.Spec.PA.NumericSyntax.Model.General
open scoped Aperture.PRA.Packed
attribute [local irreducible] remainingPR verifyPR

def graphArgs : Fin 2→Term := Fin.cases (.var 2) (Fin.cases (.var 1) Fin.elim0)
def graphTemplate : Form := PALogic.PRRepresentation.compile remainingPR graphArgs .zero
def bodyRawProgram : PR 1 := two formSubPR (constant (formCode graphTemplate)) (pair (constant 2) (one numeralRaw (.proj 0)))
def bodyProgram : PR 1 := canonF bodyRawProgram
def stopTime : PR 3 := .proj 1
def pack2 : PR 2 := inc (pair (.proj 0) (inc (pair (.proj 1) .zero)))

section Models
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

theorem bodyProgramExact (b : SigmaWitness.Body) (hb : b.form=graphTemplate) (hn : NoBinder 2 b) (n : M) :
    at1 bodyProgram n=pairN (at1 formHeightPR (bodySubM 2 n b)) (bodySubM 2 n b) := by
  unfold bodyProgram at1
  rw [canonFE]
  unfold bodyRawProgram
  rw [twoE,constE,pairE,constE,oneE,Equations.proj]
  change canonFN (at2 formSubPR (lit (formCode graphTemplate)) (pairN (lit 2) (at1 numeralRaw n)))=_
  rw [←hb,bodySubExact _ _ _ hn]
  rfl

theorem pack2Exact (a b : M) : at2 pack2 a b=consN a (consN b Z) := by
  unfold at2 pack2
  rw [Aperture.PRA.incE,pairE,Equations.proj,Aperture.PRA.incE,pairE,Equations.proj,Equations.zero];rfl

theorem stopModel (n w r : M) (h : at3 verifyPR (at1 bodyProgram n) (at2 pack2 Z w) r=O) :
    at2 remainingPR n (at3 stopTime n w r)=Z := by
  obtain ⟨b,hb,hn⟩:=graphBodyExists remainingPR graphArgs .zero 2 (by decide)
  change b.form=graphTemplate at hb
  rw [bodyProgramExact b hb hn,pack2Exact] at h
  have eq:=graphReceiptValue remainingPR graphArgs .zero b hb 2 hn n (consN Z (consN w Z)) r h
  have ve : (fun i=>termValueM ((packedEnv (consN Z (consN w Z))).update 2 n) (graphArgs i))=
      push n (push w Fin.elim0) := by
    funext i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun z=>z.elim0) j) i
    · change ((packedEnv (consN Z (consN w Z))).update 2 n) 2=n
      simp [General.Env.update]
    · change ((packedEnv (consN Z (consN w Z))).update 2 n) 1=w
      simp only [General.Env.update,show (1:Nat)≠2 by decide,ite_false,packedEnv]
      change at2 wordGetDPR (S Z) (consN Z (consN w Z))=w
      rw [getSucc,getZero]
  rw [ve] at eq
  change at2 remainingPR n w=Z at eq
  unfold stopTime at3
  rw [Equations.proj]
  exact eq
end Models

theorem stopDerives : Object.Derives plain
    [.eq (.three verifyPR (.one bodyProgram (.var 2)) (.two pack2 .zero (.var 1)) (.var 0)) (.succ .zero)]
    (.eq (.two remainingPR (.var 2) (.three stopTime (.var 2) (.var 1) (.var 0))) .zero) := by
  apply Object.complete
  intro M _ _ _ ν h
  have hp := h _ List.mem_cons_self
  simp only [Fm.holds,Tm.valTwo,Tm.valThree,Tm.valOne,Tm.valSucc,Tm.valZero,Tm.val] at hp ⊢
  exact stopModel _ _ _ hp

#print axioms stopModel
#print axioms stopDerives
end OrdinalAnalysis.PAReflection.Reverse
