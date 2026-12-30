import StockD4CompanionInvariant
import StockD4SourceLegal
import StockD4ScopedFamilyCode
import StockD4SameSeats

/-! The boot wrapper is chosen only after local source production and
source-prefix validity are proved. It does not rewrite in a replacement
Plan or reuse a source-erased unrelated instruction. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4SharedBoot
open Bridge Code StockSponsor.PRA
open StockD4ScopedFamilyCode (codeOk)
open StockD4SourceLegal (valid)
open StockD4CompanionRows (runRoot)
open StockD4CompanionInvariant (Local wanted)
open StockD4CodeHeader (plan plan_eval)
open StockD4RootRoof (rootM initRoot)
open StockModelRootCutBoundary (cfg)
open StockSponsorOriginalImageBase (rootAddress)
open StockSponsorOriginalRawProof (provesPR)
open StockIndexedSourcePRSupportRoot (supportRoot)
open StockModelEmptyGuardRoster (one_m src_m)
variable {M : Type} [Ops M] [Model M]

def body (builder : PR 3) : PR 1 := one (runRoot builder)
  (one rootAddress (one supportRoot (.proj 0)))
def boot (builder : PR 3) : PR 1 := initRoot (body builder)

theorem body_eq (builder : PR 3) (p : M) :
    at1 (body builder) p = at1 (runRoot builder) (at1 rootAddress (cfg p)) := by
  rw [body,one_m,one_m,one_m,src_m]
  rfl

theorem appeared (builder : PR 3) (local' : Local (M:=M) valid codeOk builder)
    (p : M) (admit : at1 provesPR p = O)  :
    wanted codeOk (at1 rootAddress (cfg p)) (at1 (body builder) p) := by
  rw [body_eq]
  apply StockD4CompanionInvariant.root valid codeOk builder local' _ _ (StockD4SourceLegal.original_root p admit)
  rw [StockModelRootPlanAt.rootAddress_exact,StockModelRootCutBoundary.root_id,fstPair]
  exact ((provesPR_iff p).mp admit).1

theorem actual (builder : PR 3) (local' : Local (M:=M) valid codeOk builder)
    (p : M) (admit : at1 provesPR p = O)  :
    let w := at1 (boot builder) p
    at2 codeOk (G w) (F w) = O ∧
    at2 StockSponsor.Number.fillPR (at1 StockD4CodeHeader.planPR (G w)) (seatsM (F w)) =
      at1 StockSponsor.Number.closedPR p := by
  dsimp only
  have q := appeared builder local' p admit
  have ro : at1 StockSponsor.Static.Occurrence.target.out.pr (at1 rootAddress (cfg p)) = (rootM : M) :=
    StockD4OldRootSigned.roof p admit
  constructor
  · rw [boot,StockD4RootRoof.init_eval,sndPair,fstPair]
    rw [← ro]
    exact q.1
  · unfold boot
    apply StockD4RootRoof.seed_price _ p admit
    · rw [plan_eval,q.2,StockModelCutRootParent.initial_plan,StockModelRootPlanAt.rootAddress_exact,
        StockModelRootCutBoundary.root_id]
    · exact (StockD4SameSeats.same_seats p admit).symm

#print axioms appeared
#print axioms actual
end Aperture.PRA.StockD4SharedBoot
