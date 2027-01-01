import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralGraphTotalReady
import ParameterFreeReadersCoding.PRGraphEquations
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.PRA
open _root_.ParameterFreeReaders.Buchholz.ID.PRSource

theorem graphEquationClausePRA (history : PR 2) (op : PR 3) {n m : Nat}
    (p : PR n) (q : PR m) (xs zs : List NTerm) (hxs : xs.length=n) (hzs : zs.length=m) (y : NTerm)
    (law : ∀ (M : Type) [Ops M] [Model M] (ν : Nat→M),eval p (modelValuation xs ν n)=eval q (modelValuation zs ν m)) :
    ClauseProof history op [graphAtom q zs y,(graphAtom p xs y).neg] := by
  apply clauseProofOfModel _ _ _ (by simp [graphAtom,Formula.neg,Formula.arithmeticLiteral])
  intro M _ _ ν
  classical
  by_cases he:(praNTerm y).val ν=eval p (modelValuation xs ν n)
  · exact ⟨_,by simp,(graphAtomModel history op q zs hzs y ν).mpr (he.trans (law M ν))⟩
  · exact ⟨_,by simp,(graphAtomNegModel history op p xs hxs y ν).mpr he⟩

namespace PRAReady
variable {history : PR 2} {op : PR 3} {B : Bank} {truth : Nat→List Nat→Bool}

theorem graphFunctional {n : Nat} (parity : GraphParity truth)
    (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y)
    (p : PR n) (xs : List NTerm) (hxs : xs.length=n) (y z : NTerm) :
    PRAReady history op (PRSource.graphFunctional (B:=B) parity eqSymbol hEq p xs hxs y z) := by
  unfold PRSource.graphFunctional
  exact atomic _ _ _ (graphFunctionalClausePRA history op p xs hxs y z)

theorem graphEquation {n m : Nat} (parity : GraphParity truth)
    (p : PR n) (q : PR m) (xs zs : List NTerm) (hxs : xs.length=n) (hzs : zs.length=m) (y : NTerm)
    (eqn : ∀ env,p.eval (valuation xs env n)=q.eval (valuation zs env m))
    (law : ∀ (M : Type) [Ops M] [Model M] (ν : Nat→M),eval p (modelValuation xs ν n)=eval q (modelValuation zs ν m)) :
    PRAReady history op (PRSource.graphEquation (B:=B) parity p q xs zs hxs hzs y eqn) := by
  unfold PRSource.graphEquation
  exact atomic _ _ _ (graphEquationClausePRA history op p q xs zs hxs hzs y law)

#print axioms graphFunctional
#print axioms graphEquation
end PRAReady
end ParameterFreeReaders.Buchholz.ID.Candidates
