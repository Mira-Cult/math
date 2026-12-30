import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedFormCase

/-!
**Search terms** · formula induction | sorted binder path | quantifier-free recursion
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

def belowPath (a path : M) :=
  cond (fieldM a 0 ⊖ₚ lit 6) path (consN (fieldM a 1) path)

theorem same_path (j : Nat) (h : j ≤ 6) (a b path : M) :
    belowPath (node2M j a b) path = path := by
  rw [belowPath,fieldM_node2_0,show (lit j : M) ⊖ₚ lit 6 = Z from Template.lit_le h,condZ]

theorem more_path (j : Nat) (h : 6 < j) (a b path : M) :
    belowPath (node2M j a b) path = consN a path := by
  have lt : (lit 6 : M) <ₚ lit j := Template.lit_le h
  rw [belowPath,fieldM_node2_0,fieldM_node2_1,ltDiff lt,condS]

theorem form_induct (p : M → M → Prop)
    (q : QF (fun u => p (F u) (G u)))
    (step : ∀ a path, Parsed .formula a →
      (Parsed .formula (fieldM a 1) → p (fieldM a 1) path) →
      (Parsed .formula (fieldM a 2) → p (fieldM a 2) (belowPath a path)) → p a path)
    (a path : M) (ok : Parsed .formula a) : p a path := by
  let good := fun u : M => Parsed .formula (F u) → p (F u) (G u)
  let l := fun u : M => pairN (fieldM (F u) 1) (G u)
  let r := fun u : M => pairN (fieldM (F u) 2) (belowPath (F u) (G u))
  have all : ∀ u, good u := by
    refine binaryQF good F l r ?_ ?_ ?_ ?_ ?_
    · exact QF.imp (by unfold Parsed F; pra_matrix) q
    · unfold F; pra_matrix
    · unfold l F G fieldM pairN tri; pra_matrix
    · unfold r belowPath F G fieldM consN pairN tri; pra_matrix
    intro u hl hr parse
    have nz : F u ≠ Z := fun e => StockModelSourceGrammar.syntax_nonzero .formula
      (by decide) (e ▸ parse)
    unfold l good at hl
    unfold r good at hr
    rw [fstPair,sndPair] at hl
    rw [fstPair,sndPair] at hr
    exact step _ _ parse (hl (fieldM_lt_any nz _)) (hr (fieldM_lt_any nz _))
  have root := all (pairN a path)
  unfold good at root
  rw [fstPair,sndPair] at root
  exact root ok

#print axioms form_induct
end Numeric
end StockSponsor.PRA.Delayed
