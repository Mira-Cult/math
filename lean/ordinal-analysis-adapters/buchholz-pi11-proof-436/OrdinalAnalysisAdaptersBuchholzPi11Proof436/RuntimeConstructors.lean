import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RuntimeNumerals
import ParameterFreeReadersCoding.RecSourceTransitions
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.ParameterFreePathModel
open _root_.ParameterFreeReaders.Buchholz.ID.PRSource
open ParameterFreeReaders.Numeric (mk)
variable {M : Type} [Ops M] [Model M]
theorem constructorModel {n : Nat} (tag : Nat) (xs : List NTerm) (hxs : xs.length=n) (ν : Nat→M) :
    eval (constructorPR tag n) (modelValuation xs ν n)=packM (modelNumeral tag::termValues ν xs) := by
  unfold constructorPR
  rw [mkMList,List.map_ofFn]
  congr 1
  congr 1
  apply List.ext_getElem?
  intro j
  by_cases hj:j<n
  · rw [List.getElem?_eq_getElem (by simpa),List.getElem_ofFn]
    simp only [Function.comp_apply,Equations.proj,modelValuationExact xs ν n hxs]
    unfold termValues
    rw [List.getElem?_eq_getElem (by simp [hxs,hj]),List.getElem_map]
    rfl
  · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by simp [termValues,hxs];omega)]

theorem constructorGuardModel (history : PR 2) (op : PR 3) (tag n : Nat)
    (xs : List NTerm) (hxs : xs.length=n) (y : NTerm) (ν : Nat→M) :
    (praLiteral history op (graphGuard (constructorPR tag n) xs y).literal).holds ν ↔
      (praNTerm y).val ν=packM (modelNumeral tag::termValues ν xs) := by
  change (praLiteral history op (graphAtom (constructorPR tag n) xs y)).holds ν ↔ _
  rw [graphAtomModel history op _ xs hxs y ν,constructorModel tag xs hxs ν]

theorem argFrameEq : argFramePR=constructorPR 1 3 := rfl
theorem fnFrameEq : fnFramePR=constructorPR 2 2 := rfl

#print axioms constructorGuardModel
end ParameterFreeReaders.Buchholz.ID.Candidates
