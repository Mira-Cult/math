import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedEigenTerm
import StockSponsorPRADelayedSubFormula

/-!
**Search terms** · eigenparameter opening | guard stability | arbitrary parsed formula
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

open StockIndexedSourcePRLift (numLiftVar numLiftPR tmLiftPR lstep fullLiftPR liftVectorPR seqLiftPR)


def EigenOpening (b s n a p : M) :=
  plugM (ePM s n) (depth p) (render a (nest (bindScope s b) p)) =
    render a (nest (held s (ePM s n) b) p)

theorem eigen_formula (a b p s n : M) (ok : Parsed .formula a)
    (h : at1 nominalScope b = O) : EigenOpening b s n a p := by
  refine form_induct (EigenOpening b s n) ?_ ?_ a p ok
  · unfold EigenOpening depth plugM render nest foldrM F G pairN tri
    pra_matrix
  intro u r parse l m
  unfold EigenOpening at l m ⊢
  cases form_case u parse with
  | bot =>
    rw [render_bottom,render_bottom,plug_bot]
  | eq t x y px py =>
    rw [render_equal,render_equal]
    exact (eigen_term _ _ _ _ _ px h).equal (eigen_term _ _ _ _ _ py h) _
  | mem t x y px py =>
    rw [render_mem,render_mem,plug_ap,
        (eigen_term _ s n b r px h).1,(eigen_term _ s n b r py h).1]
  | neg x px =>
    rw [fieldM_node1_1] at l
    rw [render_neg,render_neg,plug_neg,l px]
  | imp x y px py =>
    rw [fieldM_node2_1] at l
    rw [fieldM_node2_2,same_path _ (by decide)] at m
    rw [render_imp,render_imp,plug_arr,l px,m py]
  | conj x y px py =>
    rw [fieldM_node2_1] at l
    rw [fieldM_node2_2,same_path _ (by decide)] at m
    rw [render_and,render_and,plug_conj,l px,m py]
  | disj x y px py =>
    rw [fieldM_node2_1] at l
    rw [fieldM_node2_2,same_path _ (by decide)] at m
    rw [render_or,render_or,plug_disj,l px,m py]
  | all t x px =>
    rw [fieldM_node2_2,more_path _ (by decide)] at m
    have sub := m px
    rw [depth,lenPR_cons,nest_cons,nest_cons] at sub
    rw [render_forall,render_forall,plug_all,plug_arr,
        plug_guard_below,depth,sub]
  | ex t x px =>
    rw [fieldM_node2_2,more_path _ (by decide)] at m
    have sub := m px
    rw [depth,lenPR_cons,nest_cons,nest_cons] at sub
    rw [render_exists,render_exists,plug_neg,plug_all,plug_neg,plug_conj,
        plug_guard_below,depth,sub]


theorem open_eigen (a b s n : M) (ok : Parsed .formula a) (h : at1 nominalScope b = O) :
    plugM (ePM s n) Z (render a (bindScope s b)) = render a (held s (ePM s n) b) := by
  have q := eigen_formula a b Z s n ok h
  unfold EigenOpening at q
  rw [depth,lenPR_Z,nest_empty,nest_empty] at q
  exact q

#print axioms open_eigen
end Numeric
end StockSponsor.PRA.Delayed
