import PAAnalysis.SigmaReceipt.SigmaReceiptSemanticBase
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open Aperture.Code Aperture.Bridge Aperture.Batch Aperture.KB

def syntaxPR : PR 3 :=
  let f := PR.proj (0:Fin 3)
  let e := PR.proj (1:Fin 3)
  let r := PR.proj (2:Fin 3)
  eqIf (one formValidPR f) (constant 1)
    (eqIf (one (mode I) r) .zero (eqIf (one (form I) r) (one second f)
      (eqIf (one (env I) r) e (one checkPR r) .zero) .zero) .zero) .zero

theorem syntaxExact (f e r : Nat) : test3 syntaxPR f e r=1 ↔
    (∃ q : Form,encodeFormula q=f) ∧ modeN r=0 ∧
      formN r=(decode f).2 ∧ envN r=e ∧ unary checkPR r=1 := by
  unfold syntaxPR test3
  simp only [runEq,runOne,runConstant,runSecond]
  change (if unary formValidPR f=1 then if unary (mode I) r=0 then
    if unary (form I) r=(decode f).2 then if unary (env I) r=e then unary checkPR r else 0 else 0 else 0 else 0)=1 ↔ _
  rw [←formValidExact]
  simp only [modeEval,formEval,envEval,runI]
  by_cases a:unary formValidPR f=1 <;> by_cases b:modeN r=0 <;>
    by_cases c:formN r=(decode f).2 <;> by_cases d:envN r=e <;> simp [a,b,c,d]

#print axioms syntaxExact
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt
