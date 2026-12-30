import StockSponsorPRADelayedLinkedDescriptor

/-!
**Search terms** · bounded job evaluation | Numerals.body | plugTree | exact budget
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

def runJob (seed height : M) :=
  let c := clauses.term
  G (run (tick c.entry c.turn) (at1 (period c.bound) (S height)) (launchM c.entry seed Z))

def gauge (w : M) := node2M 0 w Z
def job (t w D : M) := pairN (lit 2) (pairN t (pairN (gauge w) D))
def allowance (t : M) := (((t ⊕ₚ t) ⊕ₚ (t ⊕ₚ t)) ⊕ₚ t) ⊕ₚ lit 2
def complete (piece finish : M) := foldrM (Static.binary Static.Wrapping.wrapPR.out.pr) (F piece) finish
def body (t w D : M) :=
  complete (runJob (job t w D) (allowance t)) (trClashM w (fieldM t 1))

theorem body_eval (h : Rep u t) (p : Rep u w) (z : Rep u C) (x : M) :
    at1 (h.Numerals_body p z).out.pr x = body (at1 h.out.pr x) (at1 p.out.pr x) (at1 z.out.pr x) := by
  unfold Rep.Numerals_body Rep.Static_plugTree
  rw [Rep_foldRight_M,Rep_first_M,Rep.Tree_clash,args2_M,Rep.Term_value,Rep_extract_M]
  unfold Static.Task.root closeBound
  rw [show ∀ f : PR 1, at1 f x = eval f (push x Fin.elim0) from fun _ => rfl,
    rightE,twoE,iteratePR_eq_run,oneE,incE,pairE,consCodeE,constant_eval,lit_zero,oneE]
  rw [← show ∀ f : PR 1, at1 f x = eval f (push x Fin.elim0) from fun _ => rfl,
    ← show ∀ f : PR 1, at1 f x = eval f (push x Fin.elim0) from fun _ => rfl]
  unfold Rep.Job_run Rep.Gauge_ground
  simp only [Calc_plus_M,Calc_K_M,Calc_zip_M,Rep_pair_M,args2_M,lit_zero]
  rfl

#print axioms body_eval
end Linked
end StockSponsor.PRA.Delayed
