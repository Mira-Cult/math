import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedSubCases

/-!
**Search terms** · opening commutes with rendered fullSubPR | quantifier induction | original witness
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

open Static.EqProgram (equation Data zero higher)
open Static (code)
open StockD4BotRender (menu)
open StockD4OldRootSigned (FmPR)



open StockD4NominalSourceLegal (nominalScope)


open StockIndexedSourcePRNumTransform (numPR numStep src1 src2 buildNode shiftNPR substNPR substNVar shiftTmPR)


open StockIndexedSourcePRSubst (termSubPR termStep)
open StockIndexedSourcePRScope (levelPR)
open StockIndexedSourcePRTermCheck (termHasPR)
open StockModelSourceGrammar (Parsed)

open StockIndexedSourcePRSubst (fullSubPR fstep src3)

def Opening (b s w a p : M) :=
  plugM (term w b) (depth p) (render a (nest (bindScope s b) p)) =
    render (subAt s w a (amount s p)) (nest b p)

theorem plug_disj (v d x y : M) :
    plugM v d (disjM x y) = disjM (plugM v d x) (plugM v d y) := by
  rw [disjM,plug_neg,plug_conj,plug_neg,plug_neg]; rfl

theorem opens_formula (a b p s w : M) (ok : Parsed .formula a)
    (hw : Parsed .term w) (h : at1 nominalScope b = O) (level_w : level w = s) :
    Opening b s w a p := by
  refine form_induct (Opening b s w) ?_ ?_ a p ok
  · unfold Opening depth plugM render nest amount subAt key foldrM F G pairN tri
    pra_matrix
  intro u r parse l m
  unfold Opening at l m ⊢
  cases form_case u parse with
  | bot =>
    rw [case0 _ _ _ level_w,render_bottom,render_bottom,plug_bot]
  | eq t x y px py =>
    rw [case1 _ _ _ _ _ _ level_w,render_equal,render_equal]
    exact (opens_term _ _ _ _ _ px hw h level_w).equal (opens_term _ _ _ _ _ py hw h level_w) _
  | mem t x y px py =>
    rw [case2 _ _ _ _ _ _ level_w,render_mem,render_mem,plug_ap,
        (opens_term _ b r _ _ px hw h level_w).1,(opens_term _ b r _ _ py hw h level_w).1]
  | neg x px =>
    rw [fieldM_node1_1] at l
    rw [case3 _ _ _ _ level_w,render_neg,render_neg,plug_neg,l px]
  | imp x y px py =>
    rw [fieldM_node2_1] at l
    rw [fieldM_node2_2,same_path _ (by decide)] at m
    rw [case4 _ _ _ _ _ level_w,render_imp,render_imp,plug_arr,l px,m py]
  | conj x y px py =>
    rw [fieldM_node2_1] at l
    rw [fieldM_node2_2,same_path _ (by decide)] at m
    rw [case5 _ _ _ _ _ level_w,render_and,render_and,plug_conj,l px,m py]
  | disj x y px py =>
    rw [fieldM_node2_1] at l
    rw [fieldM_node2_2,same_path _ (by decide)] at m
    rw [case6 _ _ _ _ _ level_w,render_or,render_or,plug_disj,l px,m py]
  | all t x px =>
    rw [fieldM_node2_2,more_path _ (by decide)] at m
    have sub := m px
    rw [depth,lenPR_cons,nest_cons,nest_cons] at sub
    rw [case7 _ _ _ _ _ level_w px,render_forall,render_forall,plug_all,plug_arr,
        plug_guard_below,depth,sub]
  | ex t x px =>
    rw [fieldM_node2_2,more_path _ (by decide)] at m
    have sub := m px
    rw [depth,lenPR_cons,nest_cons,nest_cons] at sub
    rw [case8 _ _ _ _ _ level_w px,render_exists,render_exists,plug_neg,plug_all,plug_neg,plug_conj,
        plug_guard_below,depth,sub]

theorem open_fullSub (a b s w : M) (ok : Parsed .formula a)
    (hw : Parsed .term w) (h : at1 nominalScope b = O) (level_w : level w = s) :
    plugM (term w b) Z (render a (bindScope s b)) =
      render (eval fullSubPR (push a (push s (push Z (push w Fin.elim0))))) b := by
  have body := opens_formula a b Z s w ok hw h level_w
  unfold Opening at body
  rw [depth,lenPR_Z,nest_empty,nest_empty,amount_empty] at body
  rw [sub_root]
  exact body

#print axioms opens_formula
#print axioms open_fullSub
end Numeric
end StockSponsor.PRA.Delayed
