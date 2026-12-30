import StockSponsorPRADelayedNum

/-!
**Search terms** · numeral descriptor | arithmetic value projection | arbitrary model names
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

namespace Numeric
open Static (Rep)
open Static.NumFold (step)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockIndexedSourcePRScope (srcTag srcField testTag)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockModelEmptyGuardRoster (binary_m)


open Static.Numerals (Term)
open Static (code binary)
open StockD4OldRootSigned (cons_lit named_lit)
open StockD4RootRoof (named)
open RichGentzen (E)
open Template (numWord)

abbrev argPair := Rep.ofInput (id : Term × Term → Term × Term)
def nextNum := (Rep.ofInput (id : Term → Term)).Term_succ.out.pr
def addNum := Static.binary (argPair.first.Term_add argPair.second).out.pr
def mulNum := Static.binary (argPair.first.Term_mul argPair.second).out.pr

def describePR (v : PR 2) := runNum v (code Term.zero) nextNum addNum mulNum
def number (v : PR 2) (x u : M) := fieldM (at2 (describePR v) x u) 1

theorem zero_val : fieldM (lit (code Term.zero) : M) 1 = eZeroM := by
  have e : node1M 1 (eZeroM : M) = lit (code Term.zero) := by
    change consN (lit 1) (consN (named E.zero) (lit 0)) = _
    rw [named_lit,cons_lit,cons_lit]; rfl
  rw [← e,fieldM_node1_1]

theorem next_val (x : M) : fieldM (at1 nextNum x) 1 = eSuccM (fieldM x 1) := by
  unfold nextNum Rep.Term_succ
  rw [args2_M,fieldM_node2_1,Rep_E_succ_M,Rep.Term_value,Rep_extract_M,Rep_ofInput_M]

theorem add_val (x y : M) :
    fieldM (at2 addNum x y) 1 = eAddM (fieldM x 1) (fieldM y 1) := by
  unfold addNum Rep.Term_add argPair
  rw [binary_m,args3_M,fieldM_node3_1,Rep_E_add_M,Rep.Term_value,Rep.Term_value,Rep_extract_M,
    Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair]

theorem mul_val (x y : M) :
    fieldM (at2 mulNum x y) 1 = eMulM (fieldM x 1) (fieldM y 1) := by
  unfold mulNum Rep.Term_mul argPair
  rw [binary_m,args3_M,fieldM_node3_1,Rep_E_mul_M,Rep.Term_value,Rep.Term_value,Rep_extract_M,
    Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair]

theorem value_rec (v : PR 2) (w u : M) (nz : w ≠ Z) :
    let t := fieldM w 0
    let x := fieldM w 1
    let y := fieldM w 2
    let l := number v x u
    let r := number v y u
    number v w u =
      if t = lit 0 then fieldM (at2 v x u) 1 else if t = lit 1 then eZeroM
      else if t = lit 2 then eSuccM l else if t = lit 3 then eAddM l r else eMulM l r := by
  intro t x y l r
  unfold number describePR
  rw [step_eq _ _ _ _ _ _ _ nz]
  split
  · rfl
  split
  · exact zero_val
  split
  · exact next_val _
  split
  · exact add_val _ _
  · exact mul_val _ _

#print axioms value_rec
end Numeric
end StockSponsor.PRA.Delayed
