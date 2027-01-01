import OrdinalAnalysisAdaptersPAModel436.PANumeralInstantiation
import PALogic.NumericCheck.PACertificateRaw

/-! Embed a particular genuinely accepted numeric PA certificate and
its literal formula into any PRA model. Then instantiate at arbitrary
model numerals using the original checked constructor operations. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
variable {M : Type} [Ops M] [Aperture.PRA.Model M] {k : Nat}

theorem litEval1 (f : PR 1) (a : Nat) : at1 f (lit a : M) = lit (unary f a) := by
  unfold at1 unary
  have he : push (lit a : M) Fin.elim0 = (fun i => lit (cons a Fin.elim0 i)) := by
    funext i
    exact Fin.cases rfl (fun j=>Fin.elim0 j) i
  rw [he,evalStandard]

theorem litEval2 (f : PR 2) (a b : Nat) : at2 f (lit a : M) (lit b : M) = lit (test f a b) := by
  unfold at2 test
  have he : push (lit a : M) (push (lit b) Fin.elim0) =
      (fun i => lit (cons a (cons b Fin.elim0) i)) := by
    funext i
    exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.elim0 k) j) i
  rw [he,evalStandard]

theorem fixedForm (p : PALogic.Spec.PA.Form) (v : Fin k→M) :
    VForm (Aperture.PRA.eval (constant (encodeFormula p)) v) := by
  rw [constE]
  unfold VForm
  rw [litEval1,formOKYes]
  rfl

theorem fixedProof (c : Nat) (p : PALogic.Spec.PA.Form)
    (h : test checkedPR c (encodeFormula p) = 1) (v : Fin k→M) :
    VProof (Aperture.PRA.eval (constant c) v)
      (Aperture.PRA.eval (constant (encodeFormula p)) v) := by
  rw [constE,constE]
  unfold VProof
  rw [litEval2,h]
  rfl


theorem pairLit (a b : Nat) : pairN (lit a : M) (lit b) = lit (Aperture.Batch.encode a b) := by
  have h := litEval2 (M:=M) (Aperture.Code.pair (.proj 0) (.proj 1)) a b
  unfold at2 at h
  rw [pairE,Equations.proj,Equations.proj] at h
  unfold test at h
  rw [runPair] at h
  exact h

theorem rawLitFormula (p : PALogic.Spec.PA.Form) :
    G (lit (encodeFormula p) : M) = lit (formCode p) := by
  rw [←gE,litEval1,encodeFormula,runSecond,Aperture.Batch.decoded]

theorem fixedAll (x : Nat) (p : PALogic.Spec.PA.Form) (v : Fin k→M) :
    Aperture.PRA.eval (mkAll (constant x) (constant (encodeFormula p))) v =
      Aperture.PRA.eval (constant (encodeFormula (.all x p))) v := by
  rw [constE,mkAll,canonFE,all,binModel,constE,rawModel,constE,rawLitFormula,
    pairLit,pairLit]
  change pairN (at1 formHeightPR (lit (formCode (.all x p)))) (lit (formCode (.all x p))) =
    lit (encodeFormula (.all x p))
  rw [litEval1,formHeightExact,pairLit]
  rfl

def fixedUniversalProof (x : Nat) (p : PALogic.Spec.PA.Form) (c : Nat) : PR 1 :=
  instNumeralProof (constant x) (constant (encodeFormula p)) (constant c) (.proj 0)

def fixedUniversalForm (x : Nat) (p : PALogic.Spec.PA.Form) : PR 1 :=
  instNumeralForm (constant x) (constant (encodeFormula p)) (.proj 0)

theorem fixedUniversalValid (x : Nat) (p : PALogic.Spec.PA.Form) (c : Nat)
    (h : test checkedPR c (encodeFormula (.all x p)) = 1) (n : M) :
    VProof (at1 (fixedUniversalProof x p c) n) (at1 (fixedUniversalForm x p) n) := by
  unfold fixedUniversalProof fixedUniversalForm at1
  apply instNumeralValid
  · exact fixedForm _ _
  · rw [fixedAll]
    exact fixedProof c _ h _

#print axioms fixedUniversalValid
#print axioms fixedForm
#print axioms fixedProof
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
