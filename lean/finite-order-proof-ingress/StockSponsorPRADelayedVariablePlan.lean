import StockSponsorPRADelayedVariableSlot

/-!
**Search terms** · variable guard soundness | nominal witness | reserved quotation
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

namespace Key
open Static (Rep)
open RichGentzen (E Tree Br)
open Closing (proof shut Form fixed guard_shape)
open Numeric (held)
open Aperture.Code (left right constant)
open StockD4CodeHeader (mkPR packed)
open PortPeel (peel)
set_option maxHeartbeats 600000

open Static (Task Calc Clause Branch binary)
open Numeric (runNum no_calls)
open StockLogicalInput23 (GuardKey)
open StockModelEmptyGuardRoster (binary_m)
open Z3Source (Tm NumTm)
variable {X : Type} {u : X → Nat}

open StockD4OldRootSigned (rootG c_eval)
open StockWordFields (nth)
open Witness (frameAt tagOf)
open Roster (Visible roster guard_hit)
open Numeric (guard term readName)
open Static.Occurrence (inputWord)
open StockIndexedUnifiedPRTableAt (three)
open Aperture.Code (add pred)

variable {ctx : X → Z3Source.Ctx} {tm : X → Tm} {m : X → Nat} {a : X → E} {C : X → Br}

theorem variable_ok (ex : Bool) (p c b i : M) (h : Source (tagOf ex) p c b)
    (hit : key (nth p 3) = S (pairN (nth p 1) i))
    (fit : Visible c (nth p 1) i)
    (read : term (nth p 3) b = readName b (nth p 1) i)
    (r : Rep u ctx) (t : Rep u tm) (n : Rep u m) (e : Rep u a) (z : Rep u C) (x : M)
    (cr : at1 r.out.pr x = c) (tr : at1 t.out.pr x = nth p 3)
    (nr : at1 n.out.pr x = lit (count ex))
    (er : at1 e.out.pr x = guard (nth p 1) (term (nth p 3) b))
    (zr : at1 z.out.pr x = frameAt ex p c b) :
    let y := at2 (variableCode ex) (pairN p (pairN c b)) (frameAt ex p c b)
    at2 baseOk y (frameAt ex p c b) = O ∧
      plan y = planReserveM (at1 (r.Port_variablePlan t n e z).out.pr x) := by
  intro y
  let q := t.StockLogicalInput23_variableKey.getD (Rep.sortNat.GuardKey_mk (Rep.K 0))
  let d := n.sum (q.Port_coord r.StockLogicalInput23_guardKeys)
  have coord : at1 d.out.pr x = place ex (pairN p (pairN c b)) (pairN (nth p 1) i) := by
    change at1 (n.out.plus (q.Port_coord r.StockLogicalInput23_guardKeys).out).pr x = _
    unfold q
    rw [Calc_plus_M,nr,coordinate,Numeric.getD_val _ _ _ _ (by rw [key_eval,tr]; exact hit)]
    change _ ⊕ₚ firstSlotM _ (at1 r.Scope_keys.out.pr x) = _
    rw [StockD4GuardWidth.keys_congr _ inputWord.second.first x (pairN p (pairN c b))
      (cr.trans (c_eval ..).symm)]
    rfl
  have shape := er.trans (congrArg (guard (nth p 1))
    (read.trans (Numeric.read_atom b _ i h.2.2.2.2)))
  have pos := locate ex p c b i h fit read
  have check := Pin.pinned_ok d e z x _ _ _ shape
    (by rw [zr,er]; exact zero_hit ..) (by rw [coord,zr,er]; exact pos)
  dsimp only at check
  rw [Pin.identity_val,coord,er,zr] at check
  unfold y
  rw [variable_eq _ _ _ _ _ hit]
  exact check

#print axioms variable_ok
end Key
end StockSponsor.PRA.Delayed
