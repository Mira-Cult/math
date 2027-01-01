import L2Logic.RCA0NumberRenaming
import PALogic.PRPositiveComposition
import PALogic.PRStableSubstitution
import OrdinalAnalysisAdaptersGroundReader436.RestrictedTupleMinimum
import OrdinalAnalysisAdaptersGroundReader436.RestrictedLexDrop
import L2Logic.PRCompilerShift
/-! Exact literal arithmetic transport used to compare decoded finite rows. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace Ground.Tuple.Edge
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.ACA0.PRWellFoundedness
open L2Logic.ACA0.Context (graph graphFreeFresh compileScope safeVarOfNoBind boundNums boundNums_subst substNumFresh)
open L2Logic.CodedOmega (pairFormula)
open L2Logic.RCA0.Least.TupleRows (coord aux body coords auxs bodyFresh coordsMem auxsMem)
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation (compileRenameShift ofPARename)
open TraceArithmetic (assumeF obtainEx)
abbrev Ren := L2Logic.NumberRenaming.form
variable {Γ : List Form}
def earlier (n j k : Nat) : Form :=
  match n with
  | 0 => .lt (v (coord k)) (v (coord j))
  | n+1 => .or (.lt (v (coord k)) (v (coord j)))
      (.and (.eq (v (coord k)) (v (coord j))) (earlier n (j+1) (k+1)))
def tailShift (x : Nat) : Nat :=
  if x=1 then 17 else if x=2 then 16 else if 12≤x then x+6 else x
theorem tailShiftInject : Function.Injective tailShift := by
  intro x y h
  by_cases hx : x=1 <;> by_cases hy : y=1 <;>
    by_cases hx2 : x=2 <;> by_cases hy2 : y=2 <;>
    by_cases hxl : 12≤x <;> by_cases hyl : 12≤y <;>
    simp [tailShift,hx,hy,hx2,hy2,hxl,hyl] at h <;> omega
theorem shiftCoord (j : Nat) : tailShift (coord j)=coord (j+3) := by
  have h : 12≤coord j := by simp [coord]; omega
  simp only [tailShift,show coord j ≠ 1 by omega,show coord j ≠ 2 by omega,ite_false,h,ite_true]
  unfold coord
  omega
theorem shiftAux (j : Nat) : tailShift (aux j)=aux (j+3) := by
  have h : 12≤aux j := by simp [aux]; omega
  simp only [tailShift,show aux j ≠ 1 by omega,show aux j ≠ 2 by omega,ite_false,h,ite_true]
  unfold aux
  omega
theorem bodyRename (n j : Nat) (t : Term) :
    Ren tailShift (body n j t) =
      body n (j+3) (L2Logic.NumberRenaming.term tailShift t) := by
  induction n generalizing j t with
  | zero => simp [body,Ren,L2Logic.NumberRenaming.form,L2Logic.NumberRenaming.term,v,shiftCoord]
  | succ n ih =>
    simp [body,Form.and,pairFormula,Ren,L2Logic.NumberRenaming.form,L2Logic.NumberRenaming.term,v,shiftCoord,shiftAux,ih]
theorem earlierRename (n j k : Nat) :
    Ren tailShift (earlier n j k)=earlier n (j+3) (k+3) := by
  induction n generalizing j k with
  | zero => simp [earlier,Ren,L2Logic.NumberRenaming.form,L2Logic.NumberRenaming.term,v,shiftCoord]
  | succ n ih =>
    simp [earlier,Form.or,Form.and,Ren,L2Logic.NumberRenaming.form,L2Logic.NumberRenaming.term,v,shiftCoord,ih]
theorem bodyCodeCongr (n j : Nat) {a b : Term}
    (e : D Γ (.eq a b)) (h : D Γ (body n j a)) : D Γ (body n j b) := by
  cases n with
  | zero => exact eqTrans h e
  | succ n => exact pair (eqTrans (congrAdd (eqSymm e) (eqSymm e)) (left h)) (right h)
theorem tailGraphRename (n : Nat) :
    Ren tailShift (rel (predicate n) (v 2) (v 1)) =
      graph (predicate n) (pairTerms (v 16) (v 17)) (.num 1) := by
  unfold rel graph Ren
  rw [ofPARename,compileRenameShift _ (predicatePositive n) _ _ 12 6 tailShift]
  · congr 2
    funext i
    have e : i=0 ∨ i=1 := by omega
    rcases e with h|h <;> rw [h] <;> rfl
  · intro x hx
    unfold tailShift
    by_cases h1 : x=1 <;> by_cases h2 : x=2 <;> simp [h1,h2,show ¬12≤x by omega] <;> omega
  · intro x hx
    simp [tailShift,show x≠1 by omega,show x≠2 by omega,hx]
  · decide
  · decide
  · decide
  · decide
#print axioms bodyRename
#print axioms earlierRename
#print axioms bodyCodeCongr
#print axioms tailGraphRename
end Ground.Tuple.Edge
