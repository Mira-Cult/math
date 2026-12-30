import StockSponsorPRADelayedUniversal

/-!
**Search terms** · PA closed rendering | guarded equality | depth one and two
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


open RichGentzen (E)
open Static (Pack)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockIndexedUnifiedPRScaffold (lookupPR)
open StockRawAppend (app app_cons app_zero)
open Aperture.Code (eqIf left right constant)

variable {X : Type} {u : X → Nat} {l : X → Static.Scope} {s : X → Z3Source.SortTy}

open Static (Task Calc Clause Branch)
open Template (numWord tmWord shift)
open Z3Source (NumTm Tm)

open Z3Source (PAAxiom Fm)
open Template (principal fmWord)

def fits : NumTm → Nat → Bool
  | .var i,d => decide (i < d)
  | .zero,_ => true
  | .succ a,d => fits a d
  | .add a b,d | .mul a b,d => fits a d && fits b d

def value (a : NumTm) : M := readNum slot a

omit [Model M] in
theorem determined (a : NumTm) (d : Nat) (h : d ≤ 2) (ok : fits a d = true)
    (ν : Nat → M) (read : Reads d ν) : readNum ν a = value a := by
  unfold value
  induction a <;> rw [readNum,readNum] <;>
    simp only [fits,decide_eq_true_eq,Bool.and_eq_true] at ok
  case var i =>
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact read.1 (by omega)
    · exact read.2 (by omega)
  case succ _ ih => rw [ih ok]
  case add _ _ l r => rw [l ok.1,r ok.2]
  case mul _ _ l r => rw [l ok.1,r ok.2]

theorem eq_fits (b : M) (x y : NumTm) (d : Nat) (slots : Slots d b) (hi : d ≤ 2)
    (a : fits x d = true) (c : fits y d = true) :
    render (fmWord (Fm.eqN x y)) b = natEq (value x) (value y) := by
  rw [Fm.eqN,fmWord,show lit Z3Source.SortTy.nat.level = (Z : M) from rfl,render_eq,
    term_num x b d slots _ (determined x d hi a),term_num y b d slots _ (determined y d hi c)]

theorem all_nat (a : Fm) (b : M) :
    render (fmWord (.all .nat a)) b =
      eAllM Z (arrM (isNat (slot 0)) (render (fmWord a) (bindScope Z b))) := by
  rw [fmWord,show lit Z3Source.SortTy.nat.level = (Z : M) from rfl,render_all]

omit [Model M] in
theorem scope1 (b : M) : Slots 1 (bindScope Z b) :=
  ⟨fun _ => ⟨_,rfl⟩,by intro e; omega⟩
theorem scope2 (b : M) : Slots 2 (bindScope Z (bindScope Z b)) :=
  ⟨fun _ => ⟨_,rfl⟩,fun _ => double_scope b⟩

theorem shifted (x : NumTm) :
    liftSlot (value x : M) = readNum (fun i => slot (i+1)) x := lift_num x

theorem guard_shift : liftSlot (slot 0 : M) = slot 1 := lift_slot _

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

theorem render_pa (b n : M) (a : PAAxiom) : render (fmWord a.formula) b = shift n (Template.principal a) := by
  cases a <;> rw [PAAxiom.formula,all_nat]
  case succNeZero =>
    rw [fmWord,render_neg,eq_fits _ _ _ 1 (scope1 _) (by decide) (by decide) (by decide)]
    simp only [natEq,isNat,shifted,guard_shift]
    rfl
  case succInj =>
    rw [all_nat,fmWord,render_imp,eq_fits _ _ _ 2 (scope2 _) (by decide) (by decide) (by decide),
      eq_fits _ _ _ 2 (scope2 _) (by decide) (by decide) (by decide)]
    simp only [natEq,isNat,shifted,guard_shift]
    rfl
  all_goals
    first
    | rw [all_nat,eq_fits _ _ _ 2 (scope2 _) (by decide) (by decide) (by decide)]
    | rw [eq_fits _ _ _ 1 (scope1 _) (by decide) (by decide) (by decide)]
    simp only [natEq,isNat,shifted,guard_shift]
    rfl

theorem pa : TreeSound (M:=M) 28 Static.Provider.make5.out.pr :=
  Template.pa_of_render render_pa

#print axioms render_pa
#print axioms pa
end Numeric
end StockSponsor.PRA.Delayed
