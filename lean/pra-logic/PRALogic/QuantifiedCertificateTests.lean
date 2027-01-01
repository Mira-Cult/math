import PRALogic.QuantifiedCertificates

/-! Executable regression tests for the quantified certificate checker. -/
namespace Aperture.PRA.Quantified.Certificates.Tests
set_option maxRecDepth 4096
open Object
open Certificates

def varEq : Formula := .matrix (.eq (.var 0) (.var 0))

def reflMatrix : MatrixProof :=
  .node (.refl [] (.var 0)) (fun i => Fin.elim0 i)

def matrixLeaf : Proof :=
  .node (.matrix [] [] (.eq (.var 0) (.var 0)) reflMatrix) (fun i => Fin.elim0 i)

def universal : Proof := .node (.allI [] varEq) (fun _ => matrixLeaf)

def wrongArithmetic : Proof :=
  .node (.matrix [] [] (.eq .zero (.succ .zero)) reflMatrix) (fun i => Fin.elim0 i)

-- The eigenvariable rule must shift assumptions, not retain their raw variables.
def unshiftedHyp : Proof := .node (.hyp [varEq] varEq) (fun i => Fin.elim0 i)
def badGeneralization : Proof := .node (.allI [varEq] varEq) (fun _ => unshiftedHyp)

example : check universal ⟨[],.all varEq⟩ = true := by decide
example : check universal ⟨[],varEq⟩ = false := by decide
#guard check wrongArithmetic ⟨[],.matrix (.eq .zero (.succ .zero))⟩ == false
example : check wrongArithmetic ⟨[],.matrix (.eq .zero (.succ .zero))⟩ = false := by
  cases h : check wrongArithmetic ⟨[],.matrix (.eq .zero (.succ .zero))⟩ with
  | false => rfl
  | true =>
    have d := (check_exact _ _).mp h |>.sound
    have e := Quantified.sound d (fun _ : Nat => 0) (by simp [Assumes])
    change (0:Nat) = 1 at e
    exact False.elim (Nat.noConfusion e)
example : check badGeneralization ⟨[varEq],.all varEq⟩ = false := by decide

-- Reuse the universal result by actual quantifier elimination.
def atZero : Proof := .node (.allE [] varEq .zero) (fun _ => universal)
example : check atZero ⟨[],varEq.plug .zero⟩ = true := by decide

end Aperture.PRA.Quantified.Certificates.Tests
