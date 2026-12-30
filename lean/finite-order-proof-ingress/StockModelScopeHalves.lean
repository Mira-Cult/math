import SourceProofTransport.Indexed.StockIndexedSourcePRHeap
import StockPRAStockFields
import StockSponsorPRACoding

/-! Child address decomposition for the actual PR scope heap, in an
arbitrary model. Nothing here decodes a model word into a host Nat. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelScopeHalves
open Bridge Code
open StockIndexedSourcePRHeap (halves)
open StockSponsor.PRA (oneNeZero)
variable {M : Type} [Ops M] [Model M]

theorem input_succ (j : M) :
    at1 halves (S j) =
      cond (G (at1 halves j)) (pairN (F (at1 halves j)) O)
        (pairN (S (F (at1 halves j))) Z) := by
  unfold at1 halves
  rw [Equations.recS]
  simp only [chooseE,oneE,pairE,incE,Equations.proj,Equations.zero]
  rfl

theorem doubled (j : M) : at1 halves (j ⊕ₚ j) = pairN j Z := by
  refine Model.induction (fun j => at1 halves (j ⊕ₚ j) = pairN j Z) ?_ ?_ ?_ j
  · unfold at1
    pra_matrix
  · rw [addZ]
    unfold at1 halves
    rw [Equations.recZ,Equations.zero]
    unfold pairN
    simp only [addZ,triZ]
  · intro i ih
    have s : S i ⊕ₚ S i = S (S (i ⊕ₚ i)) := by rw [addS,addSucc]
    rw [s,input_succ,input_succ,ih,fstPair,sndPair,condZ,fstPair,sndPair,condNZ oneNeZero]

theorem child0 (j : M) : at1 halves ((j ⊕ₚ j) ⊕ₚ Z) = pairN j Z := by
  rw [addZ,doubled]

theorem child1 (j : M) : at1 halves ((j ⊕ₚ j) ⊕ₚ O) = pairN j O := by
  change at1 halves ((j ⊕ₚ j) ⊕ₚ S Z) = _
  rw [addS,addZ,input_succ,doubled,fstPair,sndPair,condZ]

#print axioms doubled
end Aperture.PRA.StockModelScopeHalves
