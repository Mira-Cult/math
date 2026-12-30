import StockSponsorPRADelayedValue

/-!
**Search terms** · numeral compiler | descriptor erasure | source variable names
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


open Z3Source (NumTm)
open Static (Scope)
open RichGentzen (Names)
open StockScopedLinkedNumber (Layout)

variable {X : Type} {u : X → Nat} {l : X → Static.Scope} {t : X → NumTm}

def oldPR (f : Rep u l) : PR 2 :=
  let lay := Rep.nil (A:=StockScopedLinkedNumber.Basis) (u:=u)
  let nm := f.namesNat
  let b := ((lay.param Nat).get? (Rep.item (A:=Nat) u)).getD
    (nm.Basis_mk (Rep.K 0) nm.Line_refl)
  Static.binary (b.Basis_atSource.Term_old nm b.Basis_toTarget).out.pr

theorem old_val (f : Rep u l) (i x : M) :
    fieldM (at2 (oldPR f) i x) 1 = at1 f.namesNat.out.pr (pairN i x) := by
  unfold oldPR
  rw [binary_m,Rep.Term_old,args3_M,fieldM_node3_1]

theorem num_at (f : Rep u l) (q : Rep u t) (x : M) :
    at1 (f.numAt q).out.pr x = number (oldPR f) (at1 q.out.pr x) x := by
  rw [Rep.numAt,Rep_change_M,Rep.Term_value,Rep_extract_M]
  unfold Rep.describe Static.NumFold.read
  rw [Calc_combine_M,Calc_input_M]
  rfl

def readNum (ν : Nat → M) : NumTm → M
  | .var i => ν i
  | .zero => eZeroM
  | .succ a => eSuccM (readNum ν a)
  | .add a b => eAddM (readNum ν a) (readNum ν b)
  | .mul a b => eMulM (readNum ν a) (readNum ν b)

set_option linter.unusedSimpArgs false in
theorem num_word (f : Rep u l) (x : M) (a : NumTm) :
    number (oldPR f) (numWord a) x =
      readNum (fun i => at1 f.namesNat.out.pr (pairN (lit i) x)) a := by
  induction a <;> rw [numWord,readNum,value_rec _ _ _ (by exact Equations.nz _)] <;>
    simp_all (config := {decide := true}) only [fieldM_node1_0,fieldM_node1_1,fieldM_node0_0,
      fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false,old_val]

#print axioms num_word
#print axioms num_at
end Numeric
end StockSponsor.PRA.Delayed
