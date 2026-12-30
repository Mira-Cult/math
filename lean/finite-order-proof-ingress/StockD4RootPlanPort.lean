import StockD4RootRoof

/-! Exact original-proof numerical root Plan port of Code201. The future
authored instruction emitter is isolated; replacing it cannot modify the
retained roof/Plan. This does not by itself certify the emitted code. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4RootPlanPort
open Bridge Code
open StockSponsorOriginalImage (planRootPR)
open StockIndexedSourcePRSupportRoot (supportRoot)
open StockD4CodeHeader (mk mkPR frame plan instr planPR)
open StockD4RootRoof (rootPR rootM initRoot)
open StockModelRootCutBoundary (cfg)
open StockSponsor.Number (closedPR fillPR)
open StockSponsorOriginalRawProof (provesPR)
open StockSponsor.PRA (seatsM)
variable {M : Type} [Ops M] [Model M]

def retainRoot (authored : PR 1) : PR 1 := mkPR rootPR (one planRootPR (one supportRoot (.proj 0))) authored
def init (authored : PR 1) : PR 1 := initRoot (retainRoot authored)

theorem retained (authored : PR 1) (p : M) :
    at1 (retainRoot authored) p =
      mk (rootM : M) (at1 planRootPR (cfg p)) (at1 authored p) := by
  let v := push p Fin.elim0
  have v0 : v 0 = p := rfl
  change eval (retainRoot authored) v = _
  rw [retainRoot,StockD4CodeHeader.packed,oneE,oneE,Equations.proj,v0]
  change mk (at1 rootPR p) _ _ = _
  rw [StockD4RootRoof.root_eval]
  rfl

theorem actual (a : PR 1) (p : M) :
    let w := G (at1 (init a) p)
    F (at1 (init a) p) = rootM ∧ frame w = rootM ∧ at1 planPR w = at1 planRootPR (cfg p) ∧
      at2 StockD4CodeHeader.expandPR w (rootM : M) = at1 a p := by
  unfold init
  rw [StockD4RootRoof.init_eval,fstPair,sndPair,retained]
  dsimp only
  rw [StockD4CodeHeader.frame_mk,StockD4CodeHeader.plan_eval,StockD4CodeHeader.plan_mk,
    StockD4CodeHeader.expand_eval,StockD4CodeHeader.instr_mk]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem price (a : PR 1) (p : M) (admit : at1 provesPR p = O)
    (sameSeats : seatsM (rootM : M) = StockModelRootSponsorImage.seedStore (cfg p)) :
    at2 fillPR (at1 planPR (G (at1 (init a) p))) (seatsM (F (at1 (init a) p))) = at1 closedPR p := by
  apply StockD4RootRoof.seed_price (retainRoot a) p admit
  · rw [StockD4CodeHeader.plan_eval,retained,StockD4CodeHeader.plan_mk]
  · exact sameSeats

#print axioms actual
#print axioms price
end Aperture.PRA.StockD4RootPlanPort
