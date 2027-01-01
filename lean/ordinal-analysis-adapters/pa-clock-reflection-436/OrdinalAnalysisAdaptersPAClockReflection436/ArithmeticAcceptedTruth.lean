import OrdinalAnalysisAdaptersPAClockReflection436.ArithmeticLeafInversion
import OrdinalAnalysisAdaptersPAClockReflection436.ArithmeticSourceTruth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.Signed.Arithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]

/-- Every admitted original arithmetic Hilbert leaf is true according to
its actual arbitrary-model quantifier-free evaluator, for every valuation.
No proof admission or arithmetic axiom is assumed beyond the supplied
original numerical checker and PRA model. -/
theorem acceptedArithmeticTruth (d f e:M)(h:VProof d f)
    (tag:F (G d)=lit 8∨F (G d)=lit 10∨F (G d)=lit 11∨F (G d)=lit 12∨F (G d)=lit 13∨F (G d)=lit 14∨F (G d)=lit 15∨F (G d)=lit 16∨F (G d)=lit 17):
    qfTruth (G f) e=O:=by
  let p:=raw (fld 0:PR 2)
  let q:=raw (fld 1:PR 2)
  rcases tag with tag|tag|tag|tag|tag|tag|tag|tag|tag
  · obtain ⟨t,_,r⟩:=acceptedUnaryTermLeaf d f h 8 (by decide) tag (eq p p) (fun t=>eqN t t) rfl eqReflRow
    rw [r];exact eqReflTruth _ _
  · obtain ⟨t,_,r⟩:=acceptedUnaryTermLeaf d f h 10 (by decide) tag (neg (eq (succ p) zero)) (fun t=>negN (eqN (succN t) zeroN)) rfl pa1Row
    rw [r];exact pa1Truth _ _
  · obtain ⟨t,u,_,_,r⟩:=acceptedBinaryTermLeaf d f h 11 (by decide) tag (imp (eq (succ p) (succ q)) (eq p q)) (fun t u=>impN (eqN (succN t) (succN u)) (eqN t u)) rfl pa2Row
    rw [r];exact pa2Truth _ _ _
  · obtain ⟨t,_,r⟩:=acceptedUnaryTermLeaf d f h 12 (by decide) tag (eq (bin 3 p zero) p) (fun t=>eqN (addN t zeroN) t) rfl pa3Row
    rw [r];exact pa3Truth _ _
  · obtain ⟨t,u,_,_,r⟩:=acceptedBinaryTermLeaf d f h 13 (by decide) tag (eq (bin 3 p (succ q)) (succ (bin 3 p q))) (fun t u=>eqN (addN t (succN u)) (succN (addN t u))) rfl pa4Row
    rw [r];exact pa4Truth _ _ _
  · obtain ⟨t,_,r⟩:=acceptedUnaryTermLeaf d f h 14 (by decide) tag (eq (bin 4 p zero) zero) (fun t=>eqN (mulN t zeroN) zeroN) rfl pa5Row
    rw [r];exact pa5Truth _ _
  · obtain ⟨t,u,_,_,r⟩:=acceptedBinaryTermLeaf d f h 15 (by decide) tag (eq (bin 4 p (succ q)) (bin 3 (bin 4 p q) p)) (fun t u=>eqN (mulN t (succN u)) (addN (mulN t u) t)) rfl pa6Row
    rw [r];exact pa6Truth _ _ _
  · obtain ⟨t,_,r⟩:=acceptedUnaryTermLeaf d f h 16 (by decide) tag (neg (lt p zero)) (fun t=>negN (ltN t zeroN)) rfl ltZeroRow
    rw [r];exact ltZeroTruth _ _
  · obtain ⟨t,u,_,_,r⟩:=acceptedBinaryTermLeaf d f h 17 (by decide) tag (iff (lt p (succ q)) (disj (lt p q) (eq p q))) (fun t u=>iffN (ltN t (succN u)) (orN (ltN t u) (eqN t u))) rfl ltSuccRow
    rw [r];exact ltSuccTruth _ _ _

#print axioms acceptedArithmeticTruth
end PALogic.Spec.PA.Signed.Arithmetic
