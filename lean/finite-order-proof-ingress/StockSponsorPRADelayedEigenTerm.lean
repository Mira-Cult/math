import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedLiftLists

/-!
**Search terms** · opening with an eigenparameter | lexical prefix | exact held name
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


theorem held_same (s n b p i : M) :
    readName (nest (held s (ePM s n) b) p) s i = replaceName (ePM s n) b p s i := by
  dsimp only [replaceName]
  by_cases hit : i = amount s p
  · rw [ite_eq_left hit,hit]
    have h := outer s Z (held s (ePM s n) b) p
    rw [addZero,held,read_head,raise_fixed _ _ (lift_p ..)] at h
    exact h
  rw [ite_eq_right hit]
  rcases leOrLt i (amount s p) with le|lt
  · rw [show i ⊖ₚ amount s p = Z from le,condZ]
    have small : i <ₚ amount s p := by
      rcases leOrLt (amount s p) i with ge|q
      · exact False.elim (hit (le_antisym_M le ge))
      exact q
    exact (inside _ _ _ _ _ small).1
  rw [ltDiff lt,condS]
  have nz : i ≠ Z := fun eq => noSuccZ _ (eq ▸ lt : S (amount s p) ≤ₚ Z)
  have le : amount s p ≤ₚ Aperture.PRA.P i := lePred (by rw [pos nz]; exact lt)
  rw [← pos nz,predS]
  exact after_held s (ePM s n) b p (Aperture.PRA.P i) le

theorem held_open (s n b p t i : M) (h : at1 nominalScope b = O) :
    Opens (ePM s n) (depth p) (readName (nest (bindScope s b) p) t i)
      (readName (nest (held s (ePM s n) b) p) t i) := by
  by_cases e : s = t
  · subst t
    rw [held_same]
    exact opens_same _ _ _ _ _ h (lift_p ..)
  rw [skip_held _ _ _ _ _ _ e]
  exact opens_other _ _ _ _ _ _ h e

theorem eigen_term (a s n b p : M) (ok : Parsed .term a) (h : at1 nominalScope b = O) :
    Opens (ePM s n) (depth p) (term a (nest (bindScope s b) p))
      (term a (nest (held s (ePM s n) b) p)) := by
  rcases term_tag _ ok with tag|tag
  · rw [term_numeric _ _ tag,term_numeric _ _ tag]
    exact transport_num (numOpens _ _) _ _ none (fun i => held_open _ _ _ _ _ i h) _
  rw [term_set_eval _ _ tag,term_set_eval _ _ tag]
  exact held_open _ _ _ _ _ _ h

#print axioms held_same
#print axioms eigen_term
end Numeric
end StockSponsor.PRA.Delayed
