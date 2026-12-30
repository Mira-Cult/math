import StockSponsorPRADelayedJobRunCalls

/-!
**Search terms** · all numerical jobs | bounded recursion | actual allowance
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

namespace Linked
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

open StockIndexedUnifiedPRScaffold (lookupPR dropPR)
open StockModelOrderedCat (size len_map)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockScopedLinkedNumber (Basis Layout)
open RichGentzen (Names Line)
open Numeric (readName)

open Static (closeBound tick period)
open Static.Numerals (Term clauses)
variable {t : X → Term} {w : X → E}
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

open Aperture.Code (eqIf)
open StockIndexedUnifiedPRTable (priorPR appendPR tablePR)
open StockLegacyInitGate (equalEval)

open Static.Numerals (Gauge)
open NumberRank (runc plus mul carry)

open Static.Numerals
open NumberLocal (box_cast Rep_answer_M historical)

open NumberLocal (kind_eval opcode_eval starts steps runs opcode kind)

theorem opcode_field (j t z : M) :
    at1 opcode (pairN j (pairN t z)) = fieldM t 0 := by
  rw [opcode_eval,sndPair,fstPair]
  by_cases h : t = Z
  · rw [h,StockPairRaw.head_zero,fieldM_Z]
  conv => rhs; rw [← cons_eta t h,fieldM_cons_zero]

theorem start_all (p D : M) : Calls starts (start p D) := by
  have h : at1 opcode (start p D) = fieldM p 0 := opcode_field ..
  rcases leOrLt (lit 4) (fieldM p 0) with high|low
  · exact dispatch_oob_all_M (by rw [h]; exact high) trivial
  obtain ⟨j,lo,e⟩ := below_lit _ _ low
  have finite : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases finite with rfl|rfl|rfl|rfl
  · refine dispatch_hit_all_M (i:=0) (h.trans e) rfl ?_
    exact startGround_calls p D
  · refine dispatch_hit_all_M (i:=1) (h.trans e) rfl ?_
    exact startPlus_calls p D e
  · refine dispatch_hit_all_M (i:=2) (h.trans e) rfl ?_
    exact startTimes_calls p D e
  · refine dispatch_hit_all_M (i:=3) (h.trans e) rfl ?_
    exact startCarry_calls p D

theorem step_all (p v D : M) : Calls steps (advance p v D) := by
  have h : at1 opcode (advance p v D) = fieldM p 0 := opcode_field ..
  rcases leOrLt (lit 4) (fieldM p 0) with high|low
  · exact dispatch_oob_all_M (by rw [h]; exact high) trivial
  obtain ⟨j,lo,e⟩ := below_lit _ _ low
  have finite : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases finite with rfl|rfl|rfl|rfl
  · refine dispatch_hit_all_M (i:=0) (h.trans e) rfl ?_
    exact stepGround_calls p v D
  · refine dispatch_hit_all_M (i:=1) (h.trans e) rfl ?_
    exact stepPlus_calls p v D e
  · refine dispatch_hit_all_M (i:=2) (h.trans e) rfl ?_
    exact stepTimes_calls p v D e
  · refine dispatch_hit_all_M (i:=3) (h.trans e) rfl ?_
    exact stepCarry_calls p v D e

theorem run_all (t p D : M) : Calls runs (work t p D) := by
  have h : at1 opcode (work t p D) = fieldM t 0 := opcode_field ..
  rcases leOrLt (lit 5) (fieldM t 0) with high|low
  · exact dispatch_oob_all_M (by rw [h]; exact high) trivial
  obtain ⟨j,lo,e⟩ := below_lit _ _ low
  have finite : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases finite with rfl|rfl|rfl|rfl|rfl
  · refine dispatch_hit_all_M (i:=0) (h.trans e) rfl ?_
    exact runOld_calls t p D
  · refine dispatch_hit_all_M (i:=1) (h.trans e) rfl ?_
    exact runZero_calls t p D
  · refine dispatch_hit_all_M (i:=2) (h.trans e) rfl ?_
    exact runSucc_calls t p D (fun z => lit_ne (M:=M) (by decide : 0 ≠ 2) (by rw [lit_zero,← e,z,fieldM_Z]))
  · refine dispatch_hit_all_M (i:=3) (h.trans e) rfl ?_
    exact runAdd_calls t p D (fun z => lit_ne (M:=M) (by decide : 0 ≠ 3) (by rw [lit_zero,← e,z,fieldM_Z]))
  · refine dispatch_hit_all_M (i:=4) (h.trans e) rfl ?_
    exact runMul_calls t p D (fun z => lit_ne (M:=M) (by decide : 0 ≠ 4) (by rw [lit_zero,← e,z,fieldM_Z]))

theorem all_calls (x : M) : Calls historical x := by
  rcases leOrLt (lit 3) (F x) with high|low
  · exact dispatch_oob_all_M (by rw [kind_eval]; exact high) trivial
  obtain ⟨j,lo,e⟩ := below_lit _ _ low
  have shape : x = pairN (lit j) (pairN (F (G x)) (G (G x))) := by
    rw [← e,StockPairRaw.pair_eta,StockPairRaw.pair_eta]
  have finite : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases finite with rfl|rfl|rfl
  · refine dispatch_hit_all_M (i:=0) ((kind_eval x).trans e) rfl ?_
    rw [shape]
    exact start_all ..
  · refine dispatch_hit_all_M (i:=1) ((kind_eval x).trans e) rfl ?_
    rw [shape,← StockPairRaw.pair_eta (G (G x))]
    exact step_all ..
  · refine dispatch_hit_all_M (i:=2) ((kind_eval x).trans e) rfl ?_
    rw [shape,← StockPairRaw.pair_eta (G (G x))]
    exact run_all ..

theorem total (x : M) : Terminates historical.entry historical.turn historical.bound height x := by
  let pre : PR 2 := inc .zero
  let post : PR 3 := inc .zero
  have a (v : M) : at2 pre Z v = O := by unfold at2 pre; rw [incE,Equations.zero]; rfl
  have b (v y : M) : at3 post Z v y = O := by unfold at3 post; rw [incE,Equations.zero]; rfl
  exact (close_rec_local_M historical.entry historical.turn historical.bound height pre post Z
    (fun w _ => (all_calls w).weaken (fun v h => ⟨h,a v⟩) (fun _ _ _ => trivial)
      (fun y _ => b w y) (Nat.le_refl _)) x (a x)).1

def result (x : M) := closeVal historical.entry historical.turn historical.bound height x

theorem actual (t w D : M) : runJob (job t w D) (allowance t) = result (work t (gauge w) D) := by
  rw [← rank_root t w D]; rfl

#print axioms total
#print axioms actual
end Linked
end StockSponsor.PRA.Delayed
