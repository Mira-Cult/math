import StockSponsorPRAOriginalIndIngress
import StockSponsorPRAFromTree

/-! The actual retained Ind provider dispatches to make2 at the exact
guarded source roof. This is byte equality for the original compiled
job before validating the produced tree, not a soundness assumption. -/
set_option warningAsError true
set_option autoImplicit false

namespace StockSponsor.PRA.Delayed.IndIngress
open Aperture.PRA
open StockSponsor.PRA
open Static.Occurrence (target)
open Static.Provider (make2 treePR leafPR)
open StockD4LeafInfer (firstArg)
open StockD4OldRootSigned (rootG FmPR)
open StockRawAppend (app)

variable {M : Type} [Ops M] [Model M]

theorem retainedIndProviderOwner (p c b : M) (source : IndSource p c b) :
    let w := pairN p (pairN c b)
    let d := at1 target.out.pr w
    let request := pairN (reqM b c d) p
    d = app (at1 rootG w) (consN (sNegM (at1 FmPR (pairN (rawIndFormula (firstArg p)) b))) Z) ∧
    at1 treePR request = at1 make2.out.pr request ∧
    at1 leafPR w = planReserveM (fromTreeM (at1 make2.out.pr request) d) := by
  intro w d request
  have tag : fieldM p 0 = lit 25 := by
    rw [(originalIndOnlyMatrix p c b source).1,fieldM_node1_0]
  have choice : at1 treePR request = at1 make2.out.pr request :=
    treePR_hit_M (i:=2) tag rfl
  have old : at1 leafPR w = planReserveM (fromTreeM (at1 treePR request) d) := by
    unfold w request d
    rw [leafPR_M,fstPair,sndPair,fstPair,sndPair] <;> rfl
  exact ⟨exactOriginalIndRoof p c b source,choice,by rw [old,choice]⟩

#print axioms retainedIndProviderOwner
end StockSponsor.PRA.Delayed.IndIngress
