import StockSponsorPRADelayedReadDispatch
import StockSponsorPRADelayedExtDiagonalInput

/-! The actual q24 diagonal ASK dispatches into the original positive-sort
branch. Reuse historical exact dispatch lemmas, not any new branch PR. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed.ExtDiagonalDispatch
open Aperture.PRA
open StockSponsor.PRA.RelateCodeModel (rawAsk)
open StockSponsor.Static.Relate (clauses setCase)
open StockModelStaticDispatch (either_entry)
open ReadDispatch (historical requests kind_model sort_model selected_left selected_right)
variable {M : Type} [Ops M] [Model M]

def job (s x y C : M) : M :=
  rawAsk (S s) Z (pairN (node2M 4 x y) (pairN Z C))

theorem selected {Pre : M → Prop} {Post : M → M → Prop} {Out : M → Prop}
    (s x y C : M) (own : BranchAllM setCase.box (job s x y C) Pre Post Out) :
    BranchAllM historical (job s x y C) Pre Post Out := by
  unfold historical requests
  apply selected_left (by rw [kind_model,job,rawAsk,fstPair])
  exact selected_right
    (by rw [sort_model,job,rawAsk,sndPair,fstPair]; exact Equations.nz _) own

theorem entry (s x y C : M) :
    at1 clauses.entry (job s x y C) =
      pairN Z (pairN O (at1 setCase.box.entry (job s x y C))) := by
  rw [ReadDispatch.entry_eq]
  unfold historical requests
  have k : at1 ReadDispatch.kindFlag (job s x y C) = Z := by
    rw [kind_model,job,rawAsk,fstPair]
  have t : at1 ReadDispatch.sortFlag (job s x y C) ≠ Z := by
    rw [sort_model,job,rawAsk,sndPair,fstPair]
    exact Equations.nz _
  rw [either_entry,k,condZ,either_entry,condNZ t]

#print axioms selected
#print axioms entry
end StockSponsor.PRA.Delayed.ExtDiagonalDispatch
