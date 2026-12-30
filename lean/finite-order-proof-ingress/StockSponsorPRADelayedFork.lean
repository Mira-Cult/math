import StockSponsorPRADelayedDuo

/-!
**Search terms** · binary pricing | orL impL andR | branch positions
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
open StockD4SourceRoofFactor (parts posList negList pos_cons neg_cons sizes)
open StockD4OldRootSigned (rootG FmPR)
open StockModelOrderedCat (size size_cons len_app)
open StockModelCutInference (seqM)
open StockModelCutRootRoutes (guards)
open StockWordFields (nth)
open StockRawAppend (app)
open Aperture.Code (constant left right)
open StockModelCutFirstCall (src)



open Aperture.Code (add eqIf sub)
open StockSponsor.Static (binary down)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockSponsor.Graph.Numeric (rev)
open StockModelCutRootRoutes (suc)
def pickPrice (side : Bool) : PR 1 :=
  right (if side then right (left src) else left (left src))
def arm (side : Bool) := Shell.affirm (constant 0)
  (.tip (duoIds ⟨3,⟨1,some 0⟩,⟨0,none⟩⟩ side) (pickPrice side) side)
def impLS := Shell.deny guards (.offer (constant 0)
  (.tip (duoIds ⟨2,⟨1,none⟩,⟨0,some 0⟩⟩ false) (pickPrice false) false) (arm true))
def orLS := Shell.deny guards (.offer (constant 0) (arm false) (arm true))

def replaceAt (p : PR 1) : PR 1 :=
  let i := left src
  eqIf i (one p (right src)) (constant 0) (add i (constant 1))
def replaceRoute (p d : PR 1) : PR 1 :=
  two (mapVec (StockSponsor.Static.binary (replaceAt p)))
    (two rev (one down (add (add p (constant 1)) d)) (constant 0)) src
def forkIds := replaceRoute atR (sub suc (constant 1))
def andRS := Shell.offer atR (.tip forkIds (pickPrice false) false) (.tip forkIds (pickPrice true) true)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
theorem bytes11 : BinaryBill 11 impLS.bill := ⟨_,rfl,rfl,rfl⟩
theorem bytes15 : BinaryBill 15 andRS.bill := ⟨_,rfl,rfl,rfl⟩
theorem bytes16 : BinaryBill 16 orLS.bill := ⟨_,rfl,rfl,rfl⟩

theorem pick_price (side : Bool) (w L R l r : M) :
    at1 (pickPrice side) (duo w L R l r) = plan (if side then r else l) := by
  unfold at1 pickPrice duo packet src
  cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true,rightE,leftE,Equations.proj]
  · exact (congrArg (fun z => G (Aperture.PRA.F z)) (fstPair _ _)).trans
      ((congrArg G (fstPair _ _)).trans (sndPair _ _))
  · exact (congrArg (fun z => G (G z)) (fstPair _ _)).trans
      ((congrArg G (sndPair _ _)).trans (sndPair _ _))

#print axioms bytes11
#print axioms bytes15
#print axioms bytes16
end StockSponsor.PRA.Delayed
