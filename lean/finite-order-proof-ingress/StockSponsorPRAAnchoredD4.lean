import StockSponsorPRAAnchoredRuntime
import StockD4AssemblyBoot
import StockD4CodeSpecializeHeader

/-!
**Search terms** · anchored runtime | AssemblyOnly | scoped specialization |
D4 validator | object PRA | targetMatrix | orderEmbedMatrix

Generate StockSponsorPRAAnchoredRuntime with generate_anchored_runtime.py.
Both program parameters are fixed PR terms, common to all models.
Assembly checks the emitted code and the original plan at each proof rule.
Specialization checks the instruction renderer on the actual scoped input.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Anchored.D4
open Aperture.Bridge (PR)
open Aperture.PRA
open Aperture.PRA.Object (Derives plain)
open StockD4AssemblyBoot (AssemblyOnly)
open StockD4ScopedFamilyCode (codeOk)
open StockD4ScopedFresh (freshScoped)
open StockD4TermSort (verifySort)
open StockD4CodeHeader (specializePR)
open StockIndexedUnifiedPRRawPlug (plugPR)

def backend (build : PR 3) (paint : PR 2) : CodeBackend where
  codePlan := StockD4CodeHeader.planPR
  codeOk := StockD4ScopedFamilyCode.codeOk
  codeExpand := StockD4CodeHeader.expandPR
  freshOk := freshScoped
  termOk := verifySort
  codeSpec := specializePR paint
  initRoot := StockD4SharedBoot.boot build

variable {M : Type} [Ops M] [Model M]

def Specializes (paint : PR 2) : Prop :=
  ∀ c s n a F t : M,
    at2 freshScoped (pairN s n) (pairN a F) = O →
    at2 verifySort s t = O →
    at2 codeOk c (consN (sNegM (at2 plugPR (pairN a Z) (ePM s n))) F) = O →
    at2 codeOk (at2 (specializePR paint) c (pairN (pairN s n) t))
      (consN (sNegM (at2 plugPR (pairN a Z) t)) F) = O

theorem laws (build : PR 3) (paint : PR 2)
    (assembly : AssemblyOnly (M := M) build) (spec : Specializes (M := M) paint) :
    Run.Laws M (backend build paint) where
  plan_nz c F ok := StockD4CodePlanNonzero.plan_nz
    (pAnd (Aperture.Code.one StockD4FrameSort.frameOk StockD4CodeBasic.f)
      (StockD4CodeMux.mux StockD4ScopedFamilyCode.clauses)) c F ok
  spec_plan c _ _ _ _ _ _ _ _ := StockD4CodeHeader.specialize_plan paint c _
  spec_ok := spec
  init_bad p _ := StockD4RootRoof.init_bad (StockD4SharedBoot.body build) p
  init_canon p m _ := StockD4RootRoof.init_canon (StockD4SharedBoot.body build) p m
  init_ok p hp := (StockD4AssemblyBoot.actual build assembly p hp).1
  init_price p hp := (StockD4AssemblyBoot.actual build assembly p hp).2
  expand_sound c F ok := by
    simp only [backend, StockD4CodeHeader.expand_eval, StockD4CodeHeader.plan_eval]
    exact StockD4ScopedFamilyCode.accepted c F ok

theorem derivations (build : PR 3) (paint : PR 2)
    (assembly : ∀ (N : Type) [Ops N] [Model N], AssemblyOnly (M := N) build)
    (spec : ∀ (N : Type) [Ops N] [Model N], Specializes (M := N) paint) :
    Derives plain [] StockSponsor.PRA.Object.targetMatrix ∧
    Derives plain [] StockSponsor.PRA.Object.orderEmbedMatrix := by
  have valid : ∀ (N : Type) [Ops N] [Model N], Run.Laws N (backend build paint) :=
    fun N _ _ => laws build paint (assembly N) (spec N)
  exact ⟨Run.runtime_derives _ valid, Run.runtime_order_derives _ valid⟩

end StockSponsor.PRA.Anchored.D4
#print axioms StockSponsor.PRA.Anchored.D4.laws
#print axioms StockSponsor.PRA.Anchored.D4.derivations
