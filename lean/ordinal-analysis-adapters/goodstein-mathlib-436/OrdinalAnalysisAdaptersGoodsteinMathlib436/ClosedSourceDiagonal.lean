import OrdinalAnalysisAdaptersGoodsteinMathlib436.SourceDiagonal
import L2LogicMathlib436.ProofNumeric
import L2LogicMathlib436.FormulaPrinterPR

/-! Actual primitive-recursive numerical certificate verification for
the certified diagonal. The concrete evaluator flag and Goodstein
formula are supplied by the already verified PR representation theorem. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.L2 PALogic.Spec.PA Aperture.Bridge
open Nat.Partrec (Code)
open Nat.Partrec.Code Denumerable OrdinalProperties.CertifiedDiagonal

theorem programTotality_prim (d : PR 3) :
    Primrec (fun e=>formCode (ofPA (programTotality d e))) := by
  let ts : Fin 3→TermFamily :=
    Fin.cases TermFamily.number (Fin.cases (.const (.var 0)) (Fin.cases (.const (.var 1)) Fin.elim0))
  have h := fAll 0 (fEx 1 (compileFamily d ts (.const (.num 1))))
  apply h.of_eq
  intro e
  have eq : (fun i=>(ts i).term e)=v3 (.num e) (.var 0) (.var 1) := by
    funext i
    refine Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.elim0 l) k) j) i
  simp [programTotality,totalityFormula,eq,TermFamily.const]

theorem sourceVerifier_prim (p : PALogic.Spec.PA.Form) (d : PR 3) :
    Primrec₂ (sourceVerifier p d) := by
  have h := L2Logic.ACA0.checkRaw_prim.comp
    ((Primrec.const (formCode (extraFormula p))).pair
      (Primrec.snd.pair ((programTotality_prim d).comp Primrec.fst)))
  apply h.of_eq
  rintro ⟨e,n⟩
  exact L2Logic.ACA0.checkRaw_exact (extraFormula p) (ofPA (programTotality d e)) n

/-- No supplied primitive-recursive realization or graph representation
premise remains. The actual source calculus, actual extra sentence and
actual evaluator totality formulas are specified by fixed p,d. -/
theorem sourceDiagonalClosed {R S : Real} (h : Compositional R S)
    (c : ModelArithmeticComprehension S) :
    ∃ (p : PALogic.Spec.PA.Form) (d : PR 3) (D : Nat→Nat),
      (∀ a : Env, p.holds a ↔ run (a 0) (a 1)=0) ∧
      (∀ e x k, d.eval (v3 e x k)=flag e x k) ∧
      Computable D ∧
      (∀ e, L2Logic.ACA0.Derives (extraPred p) (ofPA (programTotality d e)) →
        ∃ N, ∀ x≥N, ∀ y ∈ eval (ofNat Code e) x, y<D x) ∧
      ¬∃ e, L2Logic.ACA0.Derives (extraPred p) (ofPA (programTotality d e)) ∧
        ∀ x, D x ∈ eval (ofNat Code e) x := by
  obtain ⟨p,hp⟩:=zeroTestFormula
  obtain ⟨d,hd⟩:=literalFlag
  exact ⟨p,d,OrdinalProperties.CertifiedDiagonal.diagonal (certifiedSource h c p d hp hd (sourceVerifier_prim p d)),
    hp,hd,actualSourceDiagonal h c p d hp hd (sourceVerifier_prim p d)⟩

#print axioms programTotality_prim
#print axioms sourceVerifier_prim
#print axioms sourceDiagonalClosed
end OrdinalProperties.Goodstein.Coded
