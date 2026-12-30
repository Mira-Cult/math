import StockSponsorPRADelayedScope

/-!
**Search terms** · TmRec numeric case | closed numerals | exact bound slot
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

theorem no_calls (br : Branch) (rank : PR 1) (x y : M)
    (loc : BranchAllM br x (fun _ => False) (fun _ _ => True) (fun z => z = y)) :
    closeVal br.entry br.turn br.bound rank x = y := by
  obtain ⟨_,rfl,h⟩ := loc.toLocalM id (fun _ _ => trivial)
  exact (clause_unfold_M (Nat.le_refl _) (h.weaken
    (fun _ _ hh => False.elim hh.1) (Nat.le_refl _))).2

abbrev tmRules := Static.Scope.terms
def tmTable := Static.dispatch StockD4BotRender.entryTag
  [(Static.TmRec.numCase tmRules).box,(Static.TmRec.setVarCase tmRules).box]
def term (w b : M) := at1 (Static.TmRec.run tmRules).out.pr (pairN w b)

theorem term_eval {a : X → Tm} (f : Rep u l) (q : Rep u a) (x : M) :
    at1 (f.Scope_term q).out.pr x = term (at1 q.out.pr x) (at1 f.out.pr x) := by
  rw [Rep.Scope_term,Static.TmRec.applyAt,Rep_ofCode_M,Rep_pair_M]; rfl

theorem term_value (a b : M) : term a b =
    closeVal tmTable.entry tmTable.turn tmTable.bound
      (Rep.ofInput (id : Tm × Static.Scope → Tm × Static.Scope)).first.out.pr (pairN a b) := by
  unfold term Static.TmRec.run Static.combine
  exact close_eval _ _ _

def Slots (d : Nat) (b : M) : Prop :=
  (1 ≤ d → ∃ t, b = oneScope t) ∧ (2 ≤ d → ∃ t, b = twoScope t)
def Reads (d : Nat) (ν : Nat → M) : Prop :=
  (1 ≤ d → ν 0 = node1M 1 Z) ∧ (2 ≤ d → ν 1 = node1M 1 O)

theorem reads (f : Rep u l) (x : M) (d : Nat) (h : Slots d (at1 f.out.pr x)) :
    Reads d (fun i => at1 f.namesNat.out.pr (pairN (lit i) x)) := by
  constructor
  · intro lo; obtain ⟨v,e⟩ := h.1 lo; exact names_zero f x v e
  · intro lo; obtain ⟨v,e⟩ := h.2 lo; exact names_one f x v e

theorem term_num (a : NumTm) (b : M) (d : Nat) (h : Slots d b) (y : M)
    (value : ∀ ν : Nat → M, Reads d ν → readNum ν a = y) :
    term (tmWord (.num a)) b = y := by
  rw [tmWord,term_value]
  apply no_calls
  unfold tmTable
  have tag := (fm_tag (node1M 0 (numWord a)) b).trans (fieldM_node1_0 ..)
  refine dispatch_hit_all_M (i:=0) tag rfl ?_
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure,id_eq,tmRules,Static.Scope.terms,
    Static.TmRec.numCase]
  rw [num_at,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fieldM_node1_1,num_word]
  apply value
  apply reads
  rw [Rep_second_M,Rep_ofInput_M,sndPair]
  exact h

#print axioms term_num
end Numeric
end StockSponsor.PRA.Delayed
