import OrdinalAnalysisAdaptersPAClockReflection436.ReverseStopLiteral

/-! Canonical graph body for the final finite-cut proof template. It
uses the same fixed PR predicate and literal source graph formula on
both the proof-generation and receipt-readback sides. -/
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

def haltPredTwo : PR 2 := eqIf (two remainingPR (.proj 0) (.proj 1)) .zero (constant 1) .zero
def graphTemplateB : Form := PALogic.PRRepresentation.compile haltPredTwo graphArgs (.num 1)
def bodyRawProgramB : PR 1 := two formSubPR (constant (formCode graphTemplateB)) (pair (constant 2) (one numeralRaw (.proj 0)))
def bodyProgramB : PR 1 := canonF bodyRawProgramB

section Models
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable
theorem bodyProgramExactB (b : SigmaWitness.Body) (hb : b.form=graphTemplateB) (hn : NoBinder 2 b) (n : M) :
    at1 bodyProgramB n=pairN (at1 formHeightPR (bodySubM 2 n b)) (bodySubM 2 n b) := by
  unfold bodyProgramB at1
  rw [canonFE]
  unfold bodyRawProgramB
  rw [twoE,constE,pairE,constE,oneE,Equations.proj]
  change canonFN (at2 formSubPR (lit (formCode graphTemplateB)) (pairN (lit 2) (at1 numeralRaw n)))=_
  rw [←hb,bodySubExact _ _ _ hn]
  rfl

theorem stopModelB (n w r : M) (h : at3 verifyPR (at1 bodyProgramB n) (at2 pack2 Z w) r=O) :
    at2 remainingPR n (at3 stopTime n w r)=Z := by
  obtain ⟨b,hb,hn⟩:=graphBodyExists haltPredTwo graphArgs (.num 1) 2 (by decide)
  change b.form=graphTemplateB at hb
  rw [bodyProgramExactB b hb hn,pack2Exact] at h
  have eq:=graphReceiptValue haltPredTwo graphArgs (.num 1) b hb 2 hn n (consN Z (consN w Z)) r h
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
  change at2 haltPredTwo n w=O at eq
  unfold haltPredTwo at2 at eq
  simp only [eqIfE',twoE,Equations.proj,Equations.zero,constE] at eq
  change (if at2 remainingPR n w=Z then O else Z)=O at eq
  split at eq
  · rename_i h
    unfold stopTime at3;rw [Equations.proj];exact h
  · exact False.elim (Equations.nz _ eq.symm)
end Models

theorem stopDerivesB : Object.Derives plain
    [.eq (.three verifyPR (.one bodyProgramB (.var 2)) (.two pack2 .zero (.var 1)) (.var 0)) (.succ .zero)]
    (.eq (.two remainingPR (.var 2) (.three stopTime (.var 2) (.var 1) (.var 0))) .zero) := by
  apply Object.complete
  intro M _ _ _ ν h
  have hp := h _ List.mem_cons_self
  simp only [Fm.holds,Tm.valTwo,Tm.valThree,Tm.valOne,Tm.valSucc,Tm.valZero,Tm.val] at hp ⊢
  exact stopModelB _ _ _ hp

#print axioms stopDerivesB
end OrdinalAnalysis.PAReflection.Reverse
