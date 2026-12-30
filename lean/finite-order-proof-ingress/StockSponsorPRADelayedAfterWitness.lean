import StockSponsorPRADelayedWitnessRight

/-!
**Search terms** · quantifier dispatch | guard quotation obligations | object PRA descent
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

def quantifier (g h : PR 2) (a b : PR 3) :=
  branchAt 20 (unaryEmit 19 (allShell (guardProgram g)))
    (branchAt 21 a (branchAt 22 (unaryEmit 21 (exShell (guardProgram h))) b))

theorem quantified (g h : PR 2) (a b : PR 3) (left : GuardSound (M:=M) false g)
    (right : GuardSound (M:=M) true h) (allR : ScopedRow (M:=M) 20 a)
    (exL : ScopedRow (M:=M) 22 b) (j : Nat) (lo : 19 ≤ j) (hi : j < 23) :
    ScopedRow (M:=M) j (quantifier g h a b) := by
  intro p c t l r src w hl hr
  unfold quantifier
  rw [branch_value _ j _ _ _ _ _ _ _ src.2.1]
  split
  · have e : j = 19 := by omega
    subst j
    exact Witness.row19 g left p c t l r src hl hr
  rw [branch_value _ j _ _ _ _ _ _ _ src.2.1]
  split
  · have e : j = 20 := by omega
    subst j
    exact allR p c t l r src hl hr
  rw [branch_value _ j _ _ _ _ _ _ _ src.2.1]
  split
  · have e : j = 21 := by omega
    subst j
    exact Witness.row21 h right p c t l r src hl hr
  · have e : j = 22 := by omega
    subst j
    exact exL p c t l r src hl hr

theorem afterWitness (g h : PR 2) (a b : PR 3)
    (guards : ∀ (N : Type) [Ops N] [Model N], GuardSound (M:=N) false g ∧ GuardSound (M:=N) true h)
    (eigen : ∀ (N : Type) [Ops N] [Model N], ScopedRow (M:=N) 20 a ∧ ScopedRow (M:=N) 22 b)
    (theory : ∀ (N : Type) [Ops N] [Model N], Remaining N) :
    Derives plain [] StockSponsor.PRA.Object.targetMatrix ∧
    Derives plain [] StockSponsor.PRA.Object.orderEmbedMatrix := by
  refine afterPA (quantifier g h a b) ?_ theory
  intro N _ _
  exact quantified g h a b (guards N).1 (guards N).2 (eigen N).1 (eigen N).2

#print axioms afterWitness
end Nominal
end StockSponsor.PRA.Delayed
