import StockD4SourceDownEigen
import StockD4SharedBoot

/-! Nothing remains on the source validity/down half of model boot.
The outstanding assumption is the actual rule-local output builder
checker-and-old-Plan agreement for the source constructors. -/
set_option warningAsError true
set_option autoImplicit false
namespace Aperture.PRA.StockD4AssemblyBoot
open Bridge Code StockSponsor.PRA
open StockD4ScopedFamilyCode (codeOk)
open StockD4SourceLegal (valid)
open StockD4CompanionInvariant (Local wanted previous)
open StockD4SharedBoot (boot)
open StockModelSourceGrammar (Parsed)
open StockSponsorOriginalRawProof (provesPR)
variable {M : Type} [Ops M] [Model M]

def AssemblyOnly (build : PR 3) : Prop :=
  ∀ w l r : M, Parsed .proof (F w) → at1 valid w = O →
    previous codeOk w Z l → previous codeOk w O r → wanted codeOk w (at3 build w l r)

theorem source_local (build : PR 3) (assembly : AssemblyOnly (M:=M) build) :
    Local (M:=M) valid codeOk build :=
  ⟨fun w x a parse okay bit ask => StockD4SourceDownEigen.local_down w x a parse okay bit ask,
    assembly⟩

theorem actual (build : PR 3) (assembly : AssemblyOnly (M:=M) build)
    (p : M) (admit : at1 provesPR p = O) :
    let w := at1 (boot build) p
    at2 codeOk (G w) (F w) = O ∧
    at2 StockSponsor.Number.fillPR (at1 StockD4CodeHeader.planPR (G w)) (seatsM (F w)) =
      at1 StockSponsor.Number.closedPR p :=
  StockD4SharedBoot.actual build (source_local build assembly) p admit

#print axioms source_local
#print axioms actual
end Aperture.PRA.StockD4AssemblyBoot
