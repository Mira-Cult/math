import OrdinalAnalysisAdaptersPAClockReflection436.ProperOperatorViews
import OrdinalAnalysisAdaptersPAClockReflection436.CutOrientationCases
import OrdinalAnalysisAdaptersPAClockReflection436.ReceiptPay
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed Aperture.PRA.LiteralDiagonal.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
def compose4 {k:Nat}(f:PR 4)(a b c d:PR k):PR k :=
  .comp f (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d Fin.elim0))))
theorem compose4E {k:Nat}(f:PR 4)(a b c d:PR k)(v:Fin k→M):
    eval (compose4 f a b c d) v=eval f (push (eval a v) (push (eval b v) (push (eval c v) (push (eval d v) Fin.elim0)))) := by
  unfold compose4
  rw [Equations.comp]
  congr 1
  funext t
  refine Fin.cases ?_ (fun a=>Fin.cases ?_ (fun b=>Fin.cases ?_ (fun c=>Fin.cases ?_ (fun z=>Fin.elim0 z) c) b) a) t <;> rfl

def compose5 {k:Nat}(f:PR 5)(a b c d e:PR k):PR k :=
  .comp f (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (Fin.cases e Fin.elim0)))))
theorem compose5E {k:Nat}(f:PR 5)(a b c d e:PR k)(v:Fin k→M):
    eval (compose5 f a b c d e) v=eval f (push (eval a v) (push (eval b v) (push (eval c v) (push (eval d v) (push (eval e v) Fin.elim0))))) := by
  unfold compose5
  rw [Equations.comp]
  congr 1
  funext t
  refine Fin.cases ?_ (fun a=>Fin.cases ?_ (fun b=>Fin.cases ?_ (fun c=>Fin.cases ?_ (fun d=>Fin.cases ?_ (fun z=>Fin.elim0 z) d) c) b) a) t <;> rfl

/-- Structural operand-only R Pred. Its inputs are the already
computed right-hand selected rule/child and the two fixed premises.
The common dispatcher obtains them by course recursion on the
strictly smaller underlying proof term, never via proof search. -/
def rPredPR :PR 7 :=
  let A:=PR.proj (0:Fin 7)
  let l:=PR.proj (1:Fin 7)
  let rule:=PR.proj (2:Fin 7)
  let selected:=PR.proj (3:Fin 7)
  let c0:=PR.proj (4:Fin 7)
  let c1:=PR.proj (5:Fin 7)
  let j:=PR.proj (6:Fin 7)
  let i:=two rInversionIndexPR A rule
  let witness:=one ruleWitness rule
  eqIf (two rPrincipalTest A rule) (constant 1)
    (eqIf (one first rule) (constant 4)
      (chooseZero j (three rMatrixPR A l c1)
        (compose4 rResourcePR witness A l c0))
      (compose5 rUnaryChildPR i A l selected j))
    (three logicalReducePR A l selected)

def rPred (A l rule selected c0 c1 j:M):M:=
  eval rPredPR (push A (push l (push rule (push selected (push c0 (push c1 (push j Fin.elim0)))))))
theorem rPredExact (A l rule selected c0 c1 j:M):rPred A l rule selected c0 c1 j=
    if rPrincipal A rule then
      if rtag rule=lit 4 then if j=Z then rMatrixChild A l c1 else rResourceChild (rwitness rule) A l c0
      else rUnaryChild (at2 rInversionIndexPR A rule) A l selected j
    else logicalReduceM A l selected := by
  unfold rPred rPredPR
  simp only [eqIfE',twoE,oneE,Equations.proj,fE,constE,chooseE,compose4E,compose5E,Aperture.PRA.Packed.Parametric.threeEActual,ruleWitnessRead]
  change (if rPrincipal A rule then
    if rtag rule=lit 4 then cond j (rMatrixChild A l c1) (rResourceChild (rwitness rule) A l c0)
    else rUnaryChild (at2 rInversionIndexPR A rule) A l selected j else logicalReduceM A l selected)=_
  by_cases h:rPrincipal A rule
  · rw [ite_eq_left h,ite_eq_left h]
    by_cases t:rtag rule=lit 4
    · rw [ite_eq_left t,ite_eq_left t]
      by_cases z:j=Z
      · rw [z,condZ,ite_eq_left rfl]
      · rw [condNZ z,ite_eq_right z]
    · rw [ite_eq_right t,ite_eq_right t]
  · rw [ite_eq_right h,ite_eq_right h]

def ePredPR :PR 4:=
  let rule:=PR.proj (0:Fin 4)
  let selected:=PR.proj (1:Fin 4)
  let c0:=PR.proj (2:Fin 4)
  let c1:=PR.proj (3:Fin 4)
  eqIf (one eCutTest rule) (constant 1) (three eCutOrientPR (one rulePrincipal rule) c0 c1) (one eliminatePR selected)
def ePred (rule selected c0 c1:M):M:=
  eval ePredPR (push rule (push selected (push c0 (push c1 Fin.elim0))))
theorem ePredExact (rule selected c0 c1:M):
    ePred rule selected c0 c1=if eHighCut rule then eCutOrient (rprincipal rule) c0 c1 else eliminate selected := by
  unfold ePred ePredPR
  rw [eqIfE']
  simp only [oneE,Equations.proj,Aperture.PRA.Packed.Parametric.threeEActual,constE,rulePrincipalRead]
  rfl

def rStepPR :PR 2 := two Aperture.PRA.LiteralDiagonal.StepDown.prefixReceiptPR (one ordP (.proj 0)) (.proj 1)
theorem rStepExact (l s:M):at2 rStepPR l s=at2 Aperture.PRA.LiteralDiagonal.StepDown.prefixReceiptPR (ordM l) s := by
  unfold rStepPR at2
  rw [twoE,oneE,Equations.proj,Equations.proj]
  rfl

def eStepPR :PR 4 :=
  let rule:=PR.proj (0:Fin 4)
  let selected:=PR.proj (1:Fin 4)
  let c0:=PR.proj (2:Fin 4)
  let s:=PR.proj (3:Fin 4)
  eqIf (one eCutTest rule) (constant 1)
    (two Aperture.PRA.LiteralDiagonal.StepDown.eCutReceiptPR s (one ordP c0))
    (eqIf (one first rule) (constant 4)
      (two Aperture.PRA.LiteralDiagonal.StepDown.eExistentialReceiptPR s (one ordP selected))
      (two Aperture.PRA.LiteralDiagonal.StepDown.eUnaryReceiptPR s (one ordP selected)))
def eStep (rule selected c0 s:M):M:=eval eStepPR (push rule (push selected (push c0 (push s Fin.elim0))))
theorem eStepExact (rule selected c0 s:M):eStep rule selected c0 s=
    if eHighCut rule then at2 Aperture.PRA.LiteralDiagonal.StepDown.eCutReceiptPR s (ordM c0)
    else if rtag rule=lit 4 then at2 Aperture.PRA.LiteralDiagonal.StepDown.eExistentialReceiptPR s (ordM selected)
    else at2 Aperture.PRA.LiteralDiagonal.StepDown.eUnaryReceiptPR s (ordM selected) := by
  unfold eStep eStepPR
  simp only [eqIfE',oneE,twoE,Equations.proj,constE,fE]
  rfl
#print axioms rPredExact
#print axioms ePredExact
#print axioms rStepExact
#print axioms eStepExact
end PALogic.Spec.PA.Signed.Preproof
