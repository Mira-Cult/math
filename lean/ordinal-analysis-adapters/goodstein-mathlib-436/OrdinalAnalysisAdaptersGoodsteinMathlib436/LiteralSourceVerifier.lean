import L2LogicMathlib436.LiteralFormulaPrinter
import L2LogicMathlib436.LiteralProofChecker
import OrdinalAnalysisAdaptersGoodsteinMathlib436.ClosedSourceDiagonal

/-! Transparent code of the actual source verifier used in the Goodstein
separation diagonal; no choice of primitive-recursive realization. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.CodedOmega.Literal
open PALogic.Spec.PA Aperture.Bridge Aperture.Code
open OrdinalProperties.CertifiedDiagonal

def totalityCodeFamily (d : PR 3) : FCode (programTotality d) := by
  let ts : Fin 3→TermCodeFamily :=
    Fin.cases TermCodeFamily.number (Fin.cases (.const (.var 0)) (Fin.cases (.const (.var 1)) Fin.elim0))
  have h := fAll 0 (fEx 1 (Literal.compileFamily d ts (.const (.num 1))))
  apply h.ofEq
  intro e
  have eq : (fun i=>(ts i).term e)=v3 (.num e) (.var 0) (.var 1) := by
    funext i
    refine Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.elim0 l) k) j) i
  simp [programTotality,totalityFormula,eq,TermCodeFamily.const]

def verifierArgs (p : Form) (d : PR 3) : Fin 3 → PR 2 :=
  Fin.cases (constant (formCode (extraFormula p)))
    (Fin.cases (.proj 1) (Fin.cases (one (totalityCodeFamily d).program (.proj 0)) Fin.elim0))

def sourceVerifierLiteral (p : Form) (d : PR 3) : PR 2 := .comp checkRawLiteral (verifierArgs p d)

theorem sourceVerifierLiteralExact (p : Form) (d : PR 3) (e n : Nat) :
    test (sourceVerifierLiteral p d) e n=bit (sourceVerifier p d e n) := by
  rw [sourceVerifierLiteral,test,PR.eval.eq_4]
  have h : (fun i=>(verifierArgs p d i).eval (cons e (cons n Fin.elim0))) =
      cons (formCode (extraFormula p)) (cons n (cons (formCode (L2Logic.L2.ofPA (programTotality d e))) Fin.elim0)) := by
    funext i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>Fin.elim0 l) k) j) i
    · simp [verifierArgs,runConstant]
    · rfl
    · rw [verifierArgs,Fin.cases_succ,Fin.cases_succ,Fin.cases_zero,runOne]
      exact (totalityCodeFamily d).exact e
  rw [h]
  exact checkRawLiteralCertificate (extraFormula p) (L2Logic.L2.ofPA (programTotality d e)) n

#print axioms totalityCodeFamily
#print axioms sourceVerifierLiteralExact
end OrdinalProperties.Goodstein.Coded
