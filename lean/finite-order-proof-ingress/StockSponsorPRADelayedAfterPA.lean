import StockSponsorPRADelayedRender

/-!
**Search terms** · remaining source assembly | five theory providers | four quantified rules | object PRA descent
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

namespace Nominal
open Static.Provider (make0 make1 make2 make3 make4)
open Aperture.PRA.Object (Derives plain)

structure Remaining (M : Type) [Ops M] [Model M] : Prop where
  comp : TreeSound (M:=M) 23 make0.out.pr
  ext : TreeSound (M:=M) 24 make1.out.pr
  ind : TreeSound (M:=M) 25 make2.out.pr
  refl : TreeSound (M:=M) 26 make3.out.pr
  subst : TreeSound (M:=M) 27 make4.out.pr

theorem afterPA (quant : PR 3)
    (q : ∀ (N : Type) [Ops N] [Model N], ∀ j : Nat, 19 ≤ j → j < 23 → ScopedRow (M:=N) j quant)
    (h : ∀ (N : Type) [Ops N] [Model N], Remaining N) :
    Derives plain [] StockSponsor.PRA.Object.targetMatrix ∧
    Derives plain [] StockSponsor.PRA.Object.orderEmbedMatrix := by
  apply descent quant q
  intro N _ _
  have t := h N
  exact ⟨t.comp,t.ext,t.ind,t.refl,t.subst,Numeric.pa⟩

#print axioms afterPA
end Nominal
end StockSponsor.PRA.Delayed
