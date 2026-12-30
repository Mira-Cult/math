import StockSponsorPRADelayedUnary

/-!
**Search terms** · structural rule billing | weakening | contraction | unfocus | literal emitted route table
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

open StockSponsor.Static (binary down)
open StockModelCutFirstCall (src)
open StockModelCutRootRoutes (guards ant)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockSponsor.Graph.Numeric (rev)
open Aperture.Code (add sub eqIf constant left right)

def childSeq := left (left src)
def widthPR : PR 1 := add (add guards (one lenPR (field childSeq 0))) (one lenPR (field childSeq 1))
def offsetPR (side : Bool) : PR 1 := if side then add guards ant else guards

def skip (p i : PR 1) := eqIf (sub (add i (constant 1)) p) (constant 0) i (add i (constant 1))
def double (p i : PR 1) := eqIf (sub i p) (constant 0) i (sub i (constant 1))

def slotPR : PR 1 := one (field (one (left src) src) 1) (right src)

def reorder (t p i : PR 1) :=
  let d := sub i t
  eqIf (sub (add i (constant 1)) t) (constant 0) i
    (add t (eqIf d (constant 0) p (skip p (sub d (constant 1)))))

def indexPR (j : Nat) (side : Bool) : PR 1 :=
  let i := left src
  let t := one (offsetPR side) (right src)
  if j = 0 then skip t i else if j = 1 then double t i else reorder t (one slotPR (right src)) i

def remap (f n : PR 1) := two (mapVec (binary f)) (two rev (one down n) (constant 0)) src
def routePR (j : Nat) (side : Bool) := remap (indexPR j side) widthPR
def structBill (j : Nat) (side : Bool) : PR 1 :=
  pNode1 7 (pNode2 11 (routePR j side) (right (left src)))

set_option maxHeartbeats 2000000 in
theorem struct_bytes (j : Nat) (side : Bool) (h : j < 3) :
    UnaryBill (2 + 2*j + side.toNat) (structBill j side) := by
  have e : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases e with rfl|rfl|rfl <;> cases side <;> exact ⟨_,rfl,rfl,rfl⟩

#print axioms struct_bytes
end StockSponsor.PRA.Delayed
