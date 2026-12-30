import StockSponsorPRADelayedEigenLeft

/-!
**Search terms** · allR exL | object PRA | reduction to guard and terminal rules
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair)
open Aperture.PRA
open Aperture.PRA.StockWordFields (push_model tail_model)
open Aperture.PRA.StockPairRaw (cons_eta)
open StockD4CodeHeader (frame instr plan mk okPR and_eval eq_eval)
open StockD4CodeBasic (header sel f p)
open StockD4CodeSigned (vals fields sel_eval)
open StockD4CodeMux (mux chosen select)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawPaint (paintPR)
open StockIndexedUnifiedPRRawRoles (big)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]


open StockD4CodeHeader (instr_mk frame_mk plan_mk)
open StockD4CompanionInvariant (wanted previous)
open StockD4LeafInfer (tagWord firstArg)
open StockSponsor.Static.Occurrence (target inferAt)

open StockD4CodeHeader (mkPR packed)
open StockIndexedUnifiedPRScaffold (valuePR)
open Aperture.Code (constant)
open StockSponsor.Static (Rep)





namespace Nominal
open Aperture.PRA.Object (Derives plain)
open Witness (GuardSound guardProgram allShell exShell)

theorem afterEigen (g h : PR 2)
    (guards : ∀ (N : Type) [Ops N] [Model N], GuardSound (M:=N) false g ∧ GuardSound (M:=N) true h)
    (theory : ∀ (N : Type) [Ops N] [Model N], Remaining N) :
    Derives plain [] StockSponsor.PRA.Object.targetMatrix ∧
    Derives plain [] StockSponsor.PRA.Object.orderEmbedMatrix :=
  afterWitness g h (Eigen.build false Eigen.universal) (Eigen.build true Eigen.existential)
    guards (fun _ _ _ => ⟨Eigen.row20,Eigen.row22⟩) theory

#print axioms afterEigen
end Nominal
end StockSponsor.PRA.Delayed
