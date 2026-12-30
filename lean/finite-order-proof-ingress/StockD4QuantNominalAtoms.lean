import SourceProofTransport.Sponsor.StockSponsorShift
import StockSponsorPRATerminal
import StockLegacyInitGate
import StockSponsorPRACellsLaws

/-! Exact literal target operations on atomic nominal and lexical
cells, in an arbitrary PRA model, independent of quantifier assembly.
These prove the old course-of-values decoders rather than reifying
arbitrary model values as Lean objects. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace StockSponsor.PRA.Delayed.Eigen
open Aperture.Bridge (PR)
open Aperture.Code
open Aperture.PRA
open StockSponsor.Static (shiftStep replacement)
open StockIndexedUnifiedPRRawPlug (plugStep plugPR)
open StockIndexedUnifiedPRTableAt (appendAt)
open StockIndexedUnifiedPRArithmetic (matchTag field)
open StockLegacyInitGate (equalEval)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]

def upAtomPR : PR 2 := appendAt shiftStep

private theorem branch {k : Nat} (w a b : PR k) (j : Nat) (v : Fin k → M) :
    eval (matchTag w j a b) v =
      if fieldM (eval w v) 0 = lit j then eval a v else eval b v := by
  by_cases h : fieldM (eval w v) 0 = lit j
  · rw [matchTagHit w a b j v h,ite_eq_left h]
  · rw [matchTagMiss w a b j v h,ite_eq_right h]

private theorem slotNode {k : Nat} (t : PR k) (v : Fin k → M) :
    eval (StockIndexedUnifiedPRArithmetic.unary 1 t) v = node1M 1 (eval t v) := by
  rw [StockIndexedUnifiedPRArithmetic.unary,pushE,pushE,paintConstE,Equations.zero]
  rfl

private theorem plugStep_p (s n d tab x : M) :
    at3 plugStep (pairN (ePM s n) d) tab x = ePM s n := by
  let v := push (pairN (ePM s n) d) (push tab (push x Fin.elim0))
  have v0 : v 0 = pairN (ePM s n) d := rfl
  change eval plugStep v = _
  unfold plugStep
  simp (config := {decide := true}) only [branch,oneE,Equations.proj,v0,fE,fstPair,
    ePM,fieldM_node2_0,lit_eq_iff,ite_false]

theorem plug_p (s n d x : M) :
    at2 plugPR (pairN (ePM s n) d) x = ePM s n := by
  rw [plugPR,appendAt_eq,plugStep_p]

theorem up_p (s n d : M) :
    at2 upAtomPR (pairN (ePM s n) d) Z = ePM s n := by
  rw [upAtomPR,appendAt_eq]
  let tab := at2 (StockIndexedUnifiedPRTableAt.tableAt shiftStep) (pairN (ePM s n) d) Z
  let v := push (pairN (ePM s n) d) (push tab (push Z Fin.elim0))
  have v0 : v 0 = pairN (ePM s n) d := rfl
  have v1 : v 1 = tab := rfl
  change eval shiftStep v = _
  unfold shiftStep
  simp (config := {decide := true}) only [branch,oneE,Equations.proj,v0,v1,fE,fstPair,
    ePM,fieldM_node2_0,lit_eq_iff,ite_false]
  rw [threeE,Equations.proj,Equations.proj,Equations.zero,v0,v1,plugStep_p]
  rfl

theorem plug_slot (i d x : M) :
    at2 plugPR (pairN (node1M 1 i) d) x =
      if i = d then x else node1M 1 i := by
  rw [plugPR,appendAt_eq]
  let tab := at2 (StockIndexedUnifiedPRTableAt.tableAt plugStep) (pairN (node1M 1 i) d) x
  let v := push (pairN (node1M 1 i) d) (push tab (push x Fin.elim0))
  have v0 : v 0 = pairN (node1M 1 i) d := rfl
  have v2 : v 2 = x := rfl
  change eval plugStep v = _
  unfold plugStep
  simp only [branch,oneE,Equations.proj,v0,v2,fE,gE,fstPair,sndPair,
    fieldM_node1_0,fieldM_node1_1,fieldE,equalEval,ite_true]

private theorem replacement_zero (i d : M) :
    at3 replacement Z i d = node1M 1 (if i <ₚ d then i else S i) := by
  let v := push (Z : M) (push i (push d Fin.elim0))
  have v0 : v 0 = Z := rfl
  have v1 : v 1 = i := rfl
  have v2 : v 2 = d := rfl
  change eval replacement v = _
  unfold replacement
  rcases leOrLt d i with h|h
  · have no : ¬ i <ₚ d := by
      intro hi
      have pos := ltDiff hi
      change d ⊖ₚ i = Z at h
      rw [h] at pos
      exact Equations.nz _ pos.symm
    have hz : eval (.proj 2) v ≤ₚ eval (.proj 1) v := by rw [Equations.proj,Equations.proj,v2,v1]; exact h
    rw [ite_eq_right no,ltIfFalse _ _ _ _ _ hz,chooseE,Equations.proj,v0,condZ,
      slotNode,incE,Equations.proj,v1]
  · have h1 : eval (.proj 1) v <ₚ eval (.proj 2) v := by rw [Equations.proj,Equations.proj,v1,v2]; exact h
    rw [ite_eq_left h,ltIfTrue _ _ _ _ _ h1,slotNode,Equations.proj,v1]

theorem up_slot (i d : M) :
    at2 upAtomPR (pairN (node1M 1 i) d) Z =
      node1M 1 (if i <ₚ d then i else S i) := by
  rw [upAtomPR,appendAt_eq]
  let tab := at2 (StockIndexedUnifiedPRTableAt.tableAt shiftStep) (pairN (node1M 1 i) d) Z
  let v := push (pairN (node1M 1 i) d) (push tab (push Z Fin.elim0))
  have v0 : v 0 = pairN (node1M 1 i) d := rfl
  have v2 : v 2 = Z := rfl
  change eval shiftStep v = _
  unfold shiftStep
  have hit : fieldM (eval (one Aperture.Code.first (.proj 0)) v) 0 = lit 1 := by
    rw [oneE,Equations.proj,v0,fE,fstPair,fieldM_node1_0]
  rw [matchTagHit _ _ _ _ _ hit,threeE]
  simp only [oneE,Equations.proj,v0,v2,fieldE,fE,gE,fstPair,sndPair,fieldM_node1_1]
  exact replacement_zero i d

#print axioms plug_p
#print axioms up_p
#print axioms plug_slot
#print axioms up_slot
end StockSponsor.PRA.Delayed.Eigen
