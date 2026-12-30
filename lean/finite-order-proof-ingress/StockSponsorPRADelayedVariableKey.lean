import StockSponsorPRADelayedPinBuild

/-!
**Search terms** · variable key | guard index | set and numeric variables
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

def digitKey (u : X → Nat) := Static.binary (Rep.sortNat.GuardKey_mk (Rep.item (A:=Nat) u)).some.out.pr

theorem var_digit (i x : M) : at2 (digitKey u) i x = S (pairN Z i) := by
  unfold digitKey Rep.some Rep.GuardKey_mk
  rw [binary_m,Calc_succ_M,Rep_pair_M,item_rep]
  unfold Rep.sortNat
  rw [Calc_K_M,lit_zero]

theorem digit_eval {a : X → NumTm} (p : Rep u a) (x : M) (h : at1 p.out.pr x ≠ Z) :
    let w := at1 p.out.pr x
    at1 (Static.Port.fromNumeral p).out.pr x =
      if fieldM w 0 = lit 0 then S (pairN Z (fieldM w 1)) else Z := by
  intro w
  unfold Static.Port.fromNumeral
  rw [Rep_change_M]
  unfold Static.NumFold.read
  rw [Calc_combine_M,Calc_input_M]
  change at2 (runNum (digitKey u) 0 (constant 0) (Static.binary (constant 0)) (Static.binary (constant 0))) w x = _
  rw [Numeric.step_eq _ _ _ _ _ _ _ h,var_digit,binary_m]
  simp only [at1,constE,lit_zero,ite_self,w]

abbrev rules := Static.Port.variableRules
def table := Static.dispatch StockD4BotRender.entryTag
  [(Static.TmRec.numCase rules).box,(Static.TmRec.setVarCase rules).box]
def key (w : M) := at1 (Static.TmRec.run rules).out.pr (pairN w Z)

theorem key_eval {a : X → Tm} (q : Rep u a) (x : M) :
    at1 q.StockLogicalInput23_variableKey.out.pr x = key (at1 q.out.pr x) := by
  rw [Rep.StockLogicalInput23_variableKey,Static.TmRec.applyAt,Rep_ofCode_M,Rep_pair_M,Rep_K_M,lit_zero]; rfl

theorem key_value (w : M) : key w =
    closeVal table.entry table.turn table.bound
      (Rep.ofInput (id : Tm × Nat → Tm × Nat)).first.out.pr (pairN w Z) := by
  unfold key Static.TmRec.run Static.combine
  exact close_eval _ _ _

theorem key_num (w : M) (t : fieldM w 0 = lit 0) (nz : fieldM w 1 ≠ Z) :
    key w = if fieldM (fieldM w 1) 0 = lit 0 then S (pairN Z (fieldM (fieldM w 1) 1)) else Z := by
  rw [key_value]
  apply no_calls
  unfold table
  refine dispatch_hit_all_M (i:=0) ((fm_tag w Z).trans t) rfl ?_
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure,id_eq,rules,Static.Port.variableRules,
    Static.TmRec.numCase]
  rw [digit_eval _ _ (by rw [Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair]; exact nz),
    Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair]

theorem key_set (w : M) (t : fieldM w 0 = lit 1) :
    key w = S (pairN (S (fieldM w 1)) (fieldM w 2)) := by
  rw [key_value]
  apply no_calls
  unfold table
  refine dispatch_hit_all_M (i:=1) ((fm_tag w Z).trans t) rfl ?_
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure,id_eq,rules,Static.Port.variableRules,
    Static.TmRec.setVarCase]
  unfold Rep.some Rep.GuardKey_mk Rep.sortSet
  rw [Calc_succ_M,Rep_pair_M,Calc_succ_M,Rep_extract_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair]

#print axioms key_set
#print axioms key_num
#print axioms key_eval
end Key
end StockSponsor.PRA.Delayed
