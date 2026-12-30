import StockSponsorPRADelayedJobTotal

/-!
**Search terms** · job result equations | stitched contexts | actual descriptor recursion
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

open NumberLocal (kind_eval starts runs steps)
open Closing (input_fst answer_val not_empty)
open StockRawAppend (app)
open Static (Piece)

theorem finish (x y : M) (h : BranchAllM historical x
    (fun q => at1 height q <ₚ at1 height x) (fun q r => r = result q) (fun r => r = y)) :
    result x = y := by
  obtain ⟨_,rfl,tree⟩ := h.toLocalM result (fun _ _ => rfl)
  exact (clause_unfold_M (Nat.le_refl _) (tree.weaken
    (fun q _ ⟨lt,e⟩ => ⟨lt,total q,e.symm⟩) (Nat.le_refl _))).2

def joinPieces (a b : M) := pairN (app (F a) (F b)) (G b)
theorem join_eval {a b : X → Piece} (s : Rep u a) (r : Rep u b) (x : M) :
    at1 (s.Static_stitch r).out.pr x = joinPieces (at1 s.out.pr x) (at1 r.out.pr x) := by
  rw [Rep.Static_stitch,Rep_pair_M,Rep_append_M,Rep_first_M,Rep_first_M,Rep_second_M]; rfl

theorem complete_join (a b e : M) : complete (joinPieces a b) e = complete a (complete b e) := by
  unfold complete joinPieces
  rw [fstPair,foldrM_app]

def layer (i : Nat) (a p : M) := node4M i (fieldM p 1)
  (consN (pairN (lit (i-1)) (fieldM a 1)) (fieldM p 2)) a p
def hold (c p : M) := node4M 3 (fieldM p 1) (consN (pairN Z c) (fieldM p 2)) c p

theorem plus_word {b : X → Gauge} (d : Rep u t) (p : Rep u b) (x : M) :
    at1 (d.Gauge_plus p).out.pr x = layer 1 (at1 d.out.pr x) (at1 p.out.pr x) := by
  erw [Rep.Gauge_plus,args4_M,Rep.Gauge_head,Rep_extract_M,Rep_cons_M,Rep_pair_M,
    Rep.Bool_false,Calc_K_M,Rep.Term_value,Rep_extract_M,Rep.Gauge_column,Rep_extract_M]
  rfl

theorem times_word {b : X → Gauge} (d : Rep u t) (p : Rep u b) (x : M) :
    at1 (d.Gauge_times p).out.pr x = layer 2 (at1 d.out.pr x) (at1 p.out.pr x) := by
  erw [Rep.Gauge_times,args4_M,Rep.Gauge_head,Rep_extract_M,Rep_cons_M,Rep_pair_M,
    Rep.Bool_true,Calc_K_M,Rep.Term_value,Rep_extract_M,Rep.Gauge_column,Rep_extract_M]
  rfl

theorem carry_word {b : X → Gauge} (d : Rep u w) (p : Rep u b) (x : M) :
    at1 (d.Gauge_carry p).out.pr x = hold (at1 d.out.pr x) (at1 p.out.pr x) := by
  erw [Rep.Gauge_carry,args4_M,Rep.Gauge_head,Rep_extract_M,Rep_cons_M,Rep_pair_M,
    Rep.Bool_false,Calc_K_M,Rep.Gauge_column,Rep_extract_M]
  rfl

theorem result_zero (t p D : M) (h : fieldM t 0 = lit 1) :
    result (work t p D) = result (start p D) := by
  apply finish
  refine dispatch_hit_all_M (i:=2) (by rw [kind_eval,work,fstPair]) rfl ?_
  refine dispatch_hit_all_M (i:=1) ((opcode_field ..).trans h) rfl ?_
  unfold runZeroCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [runZeroIn,make]
  refine invoke_all_M ?_ (fun _ e => e.trans ?_)
  · rw [start_eval,rank_start,work_rank]
    erw [Rep_first_M,Rep_second_M,Rep_answer_M,work,sndPair,sndPair,fstPair]
    exact NumberRank.run_start_step (load p) t
  rw [start_eval,Rep_first_M,Rep_second_M]
  erw [Rep_second_M,Rep_answer_M,work,sndPair,sndPair,fstPair,sndPair]

#print axioms result_zero
end Linked
end StockSponsor.PRA.Delayed
