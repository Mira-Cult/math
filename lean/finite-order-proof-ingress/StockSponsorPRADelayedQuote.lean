import StockSponsorPRADelayedVariablePlan

/-!
**Search terms** · Port_quote | numeric residual | variable branch soundness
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

variable {l : X → Static.Scope}
open StockModelSourceGrammar (Parsed)
open StockIndexedSourcePRTermCheck (termHasPR)
open Aperture.Code (chooseZero)

theorem bit {A : Type} [Static.Pack A] {f g : X → A} {v : X → Bool}
    (r : Rep u v) (y : Rep u f) (z : Rep u g) (x : M) :
    at1 (r.ifBit y z).out.pr x =
      if at1 r.out.pr x = Z then at1 z.out.pr x else at1 y.out.pr x := by
  unfold Rep.ifBit
  rw [Calc_change_M,Calc_pick_M,Calc_K_M,lit_zero]

theorem quote_val (f : Rep u l) (r : Rep u ctx) (t : Rep u tm) (n : Rep u m)
    (e : Rep u a) (z : Rep u C) (x : M) :
    at1 (f.Port_quote r t n e z).out.pr x =
      if key (at1 t.out.pr x) = Z then at1 (f.Port_numericPlan r t n z).out.pr x
      else at1 (r.Port_variablePlan t n e z).out.pr x := by
  rw [Rep.Port_quote,bit]
  unfold Rep.isSome
  rw [Calc_change_M,Calc_pick_M,key_eval,Calc_K_M,Calc_K_M,lit_zero,lit_one]
  split <;> simp [O,Equations.nz]

def NumericCase (ex : Bool) (code : PR 2) : Prop :=
  ∀ (p c b : M), Source (tagOf ex) p c b →
    nth p 1 = Z → fieldM (nth p 3) 0 = lit 0 → Parsed .numeral (fieldM (nth p 3) 1) →
    fieldM (fieldM (nth p 3) 1) 0 ≠ lit 0 →
    ∀ {Y : Type} {v : Y → Nat} {L : Y → Static.Scope} {R : Y → Z3Source.Ctx} {T : Y → Tm}
      {N : Y → Nat} {D : Y → Br} (f : Rep v L) (r : Rep v R) (t : Rep v T) (n : Rep v N)
      (z : Rep v D) (x : M), at1 f.out.pr x = b → at1 r.out.pr x = c →
      at1 t.out.pr x = nth p 3 → at1 n.out.pr x = lit (count ex) →
      at1 z.out.pr x = frameAt ex p c b →
      let y := at2 code (pairN p (pairN c b)) (frameAt ex p c b)
      at2 baseOk y (frameAt ex p c b) = O ∧
        plan y = planReserveM (at1 (f.Port_numericPlan r t n z).out.pr x)

def program (ex : Bool) (code : PR 2) : PR 2 :=
  chooseZero (one test (.proj 0)) code (variableCode ex)

theorem quote_ok (ex : Bool) (code : PR 2) (num : NumericCase (M:=M) ex code)
    (p c b : M) (h : Source (tagOf ex) p c b)
    (f : Rep u l) (r : Rep u ctx) (t : Rep u tm) (n : Rep u m) (e : Rep u a) (z : Rep u C) (x : M)
    (fr : at1 f.out.pr x = b) (cr : at1 r.out.pr x = c) (tr : at1 t.out.pr x = nth p 3)
    (nr : at1 n.out.pr x = lit (count ex))
    (er : at1 e.out.pr x = guard (nth p 1) (term (nth p 3) b))
    (zr : at1 z.out.pr x = frameAt ex p c b) :
    let y := at2 (program ex code) (pairN p (pairN c b)) (frameAt ex p c b)
    at2 baseOk y (frameAt ex p c b) = O ∧
      plan y = planReserveM (at1 (f.Port_quote r t n e z).out.pr x) := by
  intro y
  unfold y at2 program
  rw [quote_val,tr,chooseE,oneE,Equations.proj]
  erw [test_eq]
  rcases classify _ _ _ b (Witness.operands ex p h.1 h.2.1).2 (Witness.ready ex p c b h).typed with
    ⟨k,s,a',v,ne⟩|⟨i,k,fit,read⟩
  · rw [k,ite_eq_left rfl,condZ]
    exact num p c b h s a' v ne f r t n z x fr cr tr nr zr
  · rw [k,ite_eq_right (Equations.nz _),condNZ (Equations.nz _)]
    exact variable_ok ex p c b i h k fit read r t n e z x cr tr nr er zr

#print axioms quote_ok
end Key
end StockSponsor.PRA.Delayed
