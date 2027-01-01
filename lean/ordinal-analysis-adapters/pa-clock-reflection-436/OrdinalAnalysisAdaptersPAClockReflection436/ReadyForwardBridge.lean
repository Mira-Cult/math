import OrdinalAnalysisAdaptersPAClockReflection436.ReadySourceExecutor
import OrdinalAnalysisAdaptersPAClockReflection436.ForwardControlledBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
namespace OrdinalAnalysis.PAReflection
open Aperture.PRA Aperture.PRA.Object Aperture.PRA.Quantified
open Aperture.PRA.Packed Aperture.PRA.LiteralDiagonal Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open OrdinalProperties.Goodstein.Model BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local irreducible] syntaxPR verifyPR checkedPR sentencePR freeOnlyPR remainingPR packedTwo

def readyOutputPR (C:ReadySourceCode)(out:PR 2):PR 2:=
  let q:=PR.proj (0:Fin 2)
  let t:=PR.proj (1:Fin 2)
  let p:=one second (three (readyExecPR C) (inc t) q t)
  two out p q
theorem readyOutputExact (C:ReadySourceCode)(out:PR 2)(q t:M):
    at2 (readyOutputPR C out) q t=at2 out (G (readyExec C (S t) q t)) q := by
  unfold readyOutputPR at2
  simp only [twoE,oneE,Aperture.PRA.Packed.Parametric.threeEActual,Aperture.PRA.incE,Equations.proj,gE]
  rfl

/-- Remaining exact source compiler contract: original input guard supplies
an actual code-level proper proof state and local step-down receipts.
An admitted terminal state carries an actual original truth receipt.
No ordinal totality, norm path assumption, or host truth surrogate. -/
structure ReadySourceSound (C:ReadySourceCode)(w r:PR 2):Prop where
  localSource :∀ (M:Type) [Ops M] [Model M] (f c s n:M),
    at3 syntaxPR f Z s=O→at1 freeOnlyPR (G f)=O→at2 checkedPR c (at1 sentencePR f)=O→
      ReadySourceLocal C (sourceInput f c s n)
  terminal :∀ (M:Type) [Ops M] [Model M] (f c s n p:M),
    at3 syntaxPR f Z s=O→at1 freeOnlyPR (G f)=O→at2 checkedPR c (at1 sentencePR f)=O→
    let q:=sourceInput f c s n
    at2 C.guard p q=O→at1 C.stop p=O→
      at3 verifyPR f (at2 packedTwo n (at2 w p q)) (at2 r p q)=O

theorem readySourceModel (C:ReadySourceCode)(w r:PR 2)(A:ReadySourceSound C w r)
    (f c s n t:M)(hs:at3 syntaxPR f Z s=O)(hf:at1 freeOnlyPR (G f)=O)(hc:at2 checkedPR c (at1 sentencePR f)=O)
    (ht:at2 remainingPR (readyChallenge C (sourceInput f c s n)) t=Z):
    let q:=sourceInput f c s n
    at3 verifyPR f (at2 packedTwo n (at2 (readyOutputPR C w) q t)) (at2 (readyOutputPR C r) q t)=O := by
  dsimp only
  let q:=sourceInput f c s n
  have h:=readyTerminates C q t (A.localSource M f c s n hs hf hc) ht
  dsimp only at h
  rw [readyOutputExact,readyOutputExact]
  exact A.terminal M f c s n _ hs hf hc h.1 h.2

/-- Actual literal object-PRA matrix proof from the explicitly exhibited
proper-source local compiler. The actual original stack pays the
inflated reserve and preserves the quantitative readiness guard. This
theorem does not assert that the concrete local source dictionary is supplied. -/
theorem forwardNumericalOfReady (C:ReadySourceCode)(w r:PR 2)(A:ReadySourceSound C w r):
    ForwardNumerical (readyChallengePR C) (readyOutputPR C w) (readyOutputPR C r) := by
  constructor
  apply Object.complete
  intro M _ _ _ ν h
  have hs:=h _ (List.mem_cons_self)
  have hf:=h (freeMatrix (.var 4)) (by simp)
  have hc:=h (checkedMatrix (.var 4) (.var 3)) (by simp)
  have ht:=h (stopMatrix (.one (readyChallengePR C) inputVal) (.var 0)) (by simp)
  simp only [syntaxMatrix,freeMatrix,checkedMatrix,stopMatrix,truthMatrix,inputVal,inputTerm,pairTerm,
    Fm.holds,Tm.valTwo,Tm.valThree,Tm.valOne,Tm.valSucc,Tm.valZero,Tm.val] at hs hf hc ht ⊢
  have hf':at1 freeOnlyPR (Aperture.PRA.Packed.G (ν 4))=O:=by
    unfold at1 at hf
    rw [oneE,oneE,Equations.proj,gE] at hf
    exact hf
  have pp (a b:M):at2 (Aperture.Code.pair (.proj 0) (.proj 1)) a b=pairN a b:=by
    unfold at2
    rw [pairE,Equations.proj,Equations.proj]
    rfl
  simp only [pp] at ht ⊢
  exact readySourceModel C w r A (ν 4) (ν 3) (ν 2) (ν 1) (ν 0) hs hf' hc ht
#print axioms readySourceModel
#print axioms forwardNumericalOfReady
end OrdinalAnalysis.PAReflection
