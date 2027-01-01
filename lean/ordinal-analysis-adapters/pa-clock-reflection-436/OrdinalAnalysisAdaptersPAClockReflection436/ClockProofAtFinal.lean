import OrdinalAnalysisAdaptersPAClockReflection436.QuantifierPlumbing
import OrdinalAnalysisAdaptersPAClockReflection436.ClockProofFinal
import OrdinalAnalysisAdaptersPAClockReflection436.ClockProofAtRecursor

/-! Exact final checked source proof assembly for the literal reflection
matrix. The remaining local syntax normal-form equations are named
separately; no truth or transfinite induction is assumed in this layer. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace OrdinalAnalysis.PAReflection.Source.At
open OrdinalAnalysis.PAReflection.Source
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open OrdinalAnalysis.PAReflection.Reverse
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type} [Ops M] [Model M] {k:Nat}

structure FinalOffsets where
  left : PR 1
  right : PR 1

structure FinalParity (D:FinalOffsets) (M:Type) [Ops M] [Model M] : Prop where
  missing : ∀ n:M, OnlyZero (at1 missingPR n)
  finalTag : ∀ n:M,F (G (at1 finalFormPR n))=lit 3
  finalLeft : ∀ n:M,NormalEqAt (at1 D.left n) (at2 goalPR (S (S (S n))) (at1 missingPR n)) (at1 finalLeftPR n)
  finalRight : ∀ n:M,NormalEqAt (at1 D.right n) (at1 finalRightPR n) (at1 haltCodePR n)

def acceptedClockProof (d:Templates) (O:LocalOffsets)(D:FinalOffsets) : PR 1 :=
  let a:=missingPR
  let k:=inc (inc (inc (.proj 0:PR 1)))
  let p:=two goalPR k a
  let c:=two (tiProofPR d O) k a
  let q:=finalLeftPR
  let r:=finalRightPR
  let inputProof:=four transportPR D.left p q c
  let e:=four mpPR q r (finalProofPR d) inputProof
  let h:=four transportPR D.right r haltCodePR e
  genProof .zero haltCodePR h

theorem acceptedClockModel (d:Templates) (O:LocalOffsets)(D:FinalOffsets)(P:LocalParity O M)(F:FinalParity D M)(n:M):
    VProof (at1 (acceptedClockProof d O D) n) (at1 sentencePR (at1 bodyProgramB n)) := by
  let v:=push n Fin.elim0
  let k:=S (S (S n))
  have ti:=tiProofValid d O P k (at1 missingPR n) (F.missing n)
  have hf:=finalCodeValid d (.proj 0) v
  have parts:=implicationParts finalFormPR v (proofRead hf).2.2 (F.finalTag n)
  have inputProof:=transportValid _ _ _ _ ti parts.1 (F.finalLeft n)
  let w:=push (at1 finalLeftPR n) (push (at1 finalRightPR n) (push (at1 (finalProofPR d) n)
    (push (at4 transportPR (at1 D.left n) (at2 goalPR k (at1 missingPR n)) (at1 finalLeftPR n) (at2 (tiProofPR d O) k (at1 missingPR n))) Fin.elim0)))
  have w0 : eval (.proj 0) w=at1 finalLeftPR n:=by rw [Equations.proj];rfl
  have w1 : eval (.proj 1) w=at1 finalRightPR n:=by rw [Equations.proj];rfl
  have w2 : eval (.proj 2) w=at1 (finalProofPR d) n:=by rw [Equations.proj];rfl
  have w3 : VProof (eval (.proj 3) w) (eval (.proj 0) w):=by rw [Equations.proj,w0];exact inputProof
  have hh := mpProofValid (.proj 0) (.proj 1) (.proj 2) (.proj 3) w
    (by
      simp only [mkImp,canonFE,imp,binModel,rawModel,w0,w1,w2]
      have ep:=parts.2.2
      simp only [mkImp,canonFE,imp,binModel,rawModel] at ep
      change canonFN (pairN (lit 3) (pairN (G (at1 finalLeftPR n)) (G (at1 finalRightPR n))))=at1 finalFormPR n at ep
      rw [ep];exact hf) w3 (by rw [w1];exact parts.2.1)
  rw [w1] at hh
  have tr := transportValid _ _ _ _ hh (haltCodeValid n) (F.finalRight n)
  rw [sentenceModelExact]
  unfold acceptedClockProof at1
  apply genProofValid
  simp only [threeEval,twoE,fourE,incE,Equations.proj]
  exact tr

open Aperture.PRA.Object in
theorem acceptedClockDerives (d:Templates) (O:LocalOffsets)(D:FinalOffsets)
    (P:∀ (M:Type) [Ops M] [Model M],LocalParity O M)
    (Q:∀ (M:Type) [Ops M] [Model M],FinalParity D M):
    Object.Derives plain [] (.eq (.two checkedPR (.one (acceptedClockProof d O D) (.var 0)) (.one sentencePR (.one bodyProgramB (.var 0)))) (.succ .zero)) := by
  apply Object.complete
  intro M _ _ _ ν _
  simp only [Fm.holds,Tm.valTwo,Tm.valOne,Tm.valSucc,Tm.valZero,Tm.val]
  exact acceptedClockModel d O D (P M) (Q M) (ν 0)

/-- The quantified PRA implication follows from the exact numerical
parity proof, not a standard-model reflection assumption. -/
theorem reverseFromParity (d:Templates) (O:LocalOffsets)(D:FinalOffsets)
    (P:∀ (M:Type) [Ops M] [Model M],LocalParity O M)
    (Q:∀ (M:Type) [Ops M] [Model M],FinalParity D M):
    Aperture.PRA.Quantified.Derives [] (.imp literalReflection clockFormula) := by
  obtain ⟨b,hb,hn⟩:=PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model.graphBodyExists haltPredTwo graphArgs (.num 1) 2 (by decide)
  apply reverseReductionOf bodyProgramB (acceptedClockProof d O D) (syntaxProgram 2 b) stopTime
  exact ⟨formGuardDerives b hb hn,freeGuardDerives,acceptedClockDerives d O D P Q,stopDerivesB⟩

#print axioms acceptedClockDerives
#print axioms reverseFromParity
end OrdinalAnalysis.PAReflection.Source.At
