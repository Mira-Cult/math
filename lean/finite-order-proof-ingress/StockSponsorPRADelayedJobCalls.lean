import StockSponsorPRADelayedJobMass

/-!
**Search terms** · job call bounds | actual start and step dispatch | all gauges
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
def Calls (b : Static.Branch) (w : M) :=
  BranchAllM b w (fun v => at1 height v <ₚ at1 height w) (fun _ _ => True) (fun _ => True)

omit [Model M] in
theorem uncast {Y A : Type} [Static.Pack A] {i j : Y → Nat}
    {P Q : Y → Nat → Nat → Prop} {a b : Y → A}
    {e : Task i P a = Task j Q b} {p : Task j Q b} {x : M}
    {pre out : M → Prop} {post : M → M → Prop}
    (hi : i = j) (hp : P = Q) (ha : a = b)
    (h : BranchAllM p.box x pre post out) : BranchAllM (e.mpr p).box x pre post out := by
  rw [box_cast hi hp ha]; exact h


theorem start_eval {a : X → Gauge} (p : Rep u a) (z : Rep u C) (x : M) :
    at1 (p.Job_start z).out.pr x = start (at1 p.out.pr x) (at1 z.out.pr x) := by
  rw [Rep.Job_start,Calc_zip_M,Rep_pair_M,Calc_K_M,lit_zero]; rfl

theorem step_eval {a : X → Gauge} (p : Rep u a) (v : Rep u w) (z : Rep u C) (x : M) :
    at1 (p.Job_step v z).out.pr x = advance (at1 p.out.pr x) (at1 v.out.pr x) (at1 z.out.pr x) := by
  rw [Rep.Job_step,Calc_zip_M,Rep_pair_M,Rep_pair_M,Calc_K_M,lit_one]; rfl

theorem work_eval {a : X → Gauge} (d : Rep u t) (p : Rep u a) (z : Rep u C) (x : M) :
    at1 (d.Job_run p z).out.pr x = work (at1 d.out.pr x) (at1 p.out.pr x) (at1 z.out.pr x) := by
  rw [Rep.Job_run,Calc_zip_M,Rep_pair_M,Rep_pair_M,Calc_K_M]; rfl

theorem plus_eval {a : X → Gauge} (d : Rep u t) (p : Rep u a) (x : M) :
    load (at1 (d.Gauge_plus p).out.pr x) = plus (load (at1 p.out.pr x)) (at1 d.out.pr x) := by
  rw [Rep.Gauge_plus,args4_M,load_plus _ (fieldM_node4_0 ..),fieldM_node4_4,fieldM_node4_3]

theorem times_eval {a : X → Gauge} (d : Rep u t) (p : Rep u a) (x : M) :
    load (at1 (d.Gauge_times p).out.pr x) = mul (load (at1 p.out.pr x)) (at1 d.out.pr x) := by
  rw [Rep.Gauge_times,args4_M,load_mul _ (fieldM_node4_0 ..),fieldM_node4_4,fieldM_node4_3]

theorem carry_eval {a : X → Gauge} (d : Rep u w) (p : Rep u a) (x : M) :
    load (at1 (d.Gauge_carry p).out.pr x) = carry (load (at1 p.out.pr x)) := by
  rw [Rep.Gauge_carry,args4_M,load_carry _ (fieldM_node4_0 ..),fieldM_node4_4]

theorem startGround_calls (p D : M) :
    Calls startGroundCase.box (start p D) := by
  unfold Calls startGroundCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [startGroundIn,make]
  exact pure_all_M trivial

theorem startPlus_calls (p D : M) (h : fieldM p 0 = lit 1) :
    Calls startPlusCase.box (start p D) := by
  unfold Calls startPlusCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [startPlusIn,make]
  refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M trivial)
  refine invoke_all_M ?_ (fun _ _ => trivial)
  rw [work_eval,work_rank,rank_start,load_plus p h]
  erw [Rep_extract_M,Rep_first_M,Rep_answer_M,start,sndPair,fstPair]
  erw [Rep_extract_M,Rep_first_M,Rep_answer_M,sndPair,fstPair]
  exact NumberRank.start_plus (load (fieldM p 4)) (fieldM p 3)

theorem startTimes_calls (p D : M) (h : fieldM p 0 = lit 2) :
    Calls startTimesCase.box (start p D) := by
  unfold Calls startTimesCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [startTimesIn,make]
  refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M trivial)
  refine invoke_all_M ?_ (fun _ _ => trivial)
  rw [start_eval,rank_start,rank_start,load_mul p h]
  erw [Rep_extract_M,Rep_first_M,Rep_answer_M,start,sndPair,fstPair]
  exact NumberRank.start_times (load (fieldM p 4)) (fieldM p 3)

theorem startCarry_calls (p D : M) :
    Calls startCarryCase.box (start p D) := by
  unfold Calls startCarryCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [startCarryIn,make]
  exact pure_all_M trivial

theorem stepGround_calls (p v D : M) :
    Calls stepGroundCase.box (advance p v D) := by
  unfold Calls stepGroundCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [stepGroundIn,make]
  exact pure_all_M trivial

theorem stepPlus_calls (p v D : M) (h : fieldM p 0 = lit 1) :
    Calls stepPlusCase.box (advance p v D) := by
  unfold Calls stepPlusCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [stepPlusIn,make]
  refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M trivial)
  refine invoke_all_M ?_ (fun _ _ => trivial)
  rw [step_eval,rank_advance,rank_advance,load_plus p h]
  erw [Rep_extract_M,Rep_first_M,Rep_answer_M,advance,sndPair,fstPair]
  exact NumberRank.step_plus (load (fieldM p 4)) (fieldM p 3)

theorem stepTimes_calls (p v D : M) (h : fieldM p 0 = lit 2) :
    Calls stepTimesCase.box (advance p v D) := by
  unfold Calls stepTimesCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [stepTimesIn,make]
  refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M trivial)
  refine invoke_all_M ?_ (fun _ _ => trivial)
  rw [work_eval,work_rank,carry_eval,rank_advance,load_mul p h]
  erw [Rep_extract_M,Rep_first_M,Rep_answer_M,advance,sndPair,fstPair]
  erw [Rep_extract_M,Rep_first_M,Rep_answer_M,sndPair,fstPair]
  exact NumberRank.step_times (load (fieldM p 4)) (fieldM p 3)

theorem stepCarry_calls (p v D : M) (h : fieldM p 0 = lit 3) :
    Calls stepCarryCase.box (advance p v D) := by
  unfold Calls stepCarryCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [stepCarryIn,make]
  refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M trivial)
  refine invoke_all_M ?_ (fun _ _ => trivial)
  rw [step_eval,rank_advance,rank_advance,load_carry p h]
  erw [Rep_extract_M,Rep_first_M,Rep_answer_M,advance,sndPair,fstPair]
  exact NumberRank.step_carry (load (fieldM p 4))

#print axioms startPlus_calls
#print axioms stepTimes_calls
end Linked
end StockSponsor.PRA.Delayed
