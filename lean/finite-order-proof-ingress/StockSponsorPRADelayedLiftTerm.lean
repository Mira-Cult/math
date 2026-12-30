import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedFormCase

/-!
**Search terms** · weakening under binders | lifted source term | eigen scope lookup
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

def held (s u b : M) := consN (pairN s u) b

theorem skip_held (s u b path t i : M) (ne : s ≠ t) :
    readName (nest (held s u b) path) t i = readName (nest b path) t i := by
  rcases leOrLt (amount t path) i with le|lt
  · obtain ⟨j,rfl⟩ := over _ _ le
    rw [outer,outer,held,read_skip _ _ _ _ _ ne]
  exact (inside _ _ _ _ _ lt).1

theorem after_held (s u b path i : M) (le : amount s path ≤ₚ i) :
    readName (nest (held s u b) path) s (S i) = readName (nest b path) s i := by
  obtain ⟨j,rfl⟩ := over _ _ le
  rw [← addSucc,outer,outer,held,read_tail]

theorem lift_num_at (b path x u : M) :
    numeral (nest (held Z u b) path) (at2 numLiftPR x (amount Z path)) =
      numeral (nest b path) x := by
  symm
  refine transport_num numEq _ _ (some (numLiftVar,amount Z path)) ?_ x
  intro i
  have e : at2 numLiftVar i (amount Z path) =
      node1M 0 (cond (amount Z path ⊖ₚ i) (S i) i) := by
    unfold at2 numLiftVar
    rw [src_one,chooseE,subE,incE,Equations.proj,Equations.proj]; rfl
  dsimp only
  rw [e,num_var]
  rcases leOrLt (amount Z path) i with le|lt
  · rw [show amount Z path ⊖ₚ i = Z from le,condZ,after_held _ _ _ _ _ le]
  rw [ltDiff lt,condS]
  exact (inside _ _ _ _ _ lt).1

theorem lift_tm (a s k : M) :
    let q := fieldM a 1
    let i := fieldM a 2
    at3 tmLiftPR a s k = if fieldM a 0 = lit 0 then
        cond s (node1M 0 (at2 numLiftPR q k)) a
      else if s = S q then cond (k ⊖ₚ i) (node2M 1 q (S i)) a else a := by
  unfold at3 tmLiftPR
  simp only [testTag,equalEval,source_tag,source_field,src_one,src_two,const_model,twoE,
    incE,chooseE,subE,Equations.proj]
  rfl

theorem lift_term_at (a s u b path : M) (ok : Parsed .term a) :
    term (at3 tmLiftPR a s (amount s path)) (nest (held s u b) path) =
      term a (nest b path) := by
  rw [lift_tm]
  rcases term_tag _ ok with t|t
  · rw [ite_eq_left t,term_numeric _ _ t]
    by_cases e : s = Z
    · rw [e,condZ,term_numeric _ _ (fieldM_node1_0 ..),fieldM_node1_1,lift_num_at]
    rw [condNZ e,term_numeric _ _ t]
    exact transport_num numEq _ _ none (fun i => skip_held _ _ _ _ _ i e) _
  · have ne : fieldM a 0 ≠ lit 0 := by rw [t]; exact lit_ne (by decide)
    rw [ite_eq_right ne,term_set_eval _ _ t]
    split
    · rename_i e
      rw [← e]
      rcases leOrLt (amount s path) (fieldM a 2) with le|lt
      · rw [show amount s path ⊖ₚ fieldM a 2 = Z from le,condZ,
          term_set_eval _ _ (fieldM_node2_0 ..),fieldM_node2_1,fieldM_node2_2,← e]
        exact after_held _ _ _ _ _ le
      rw [ltDiff lt,condS,term_set_eval _ _ t,← e]
      exact (inside _ _ _ _ _ lt).1
    · rename_i e
      rw [term_set_eval _ _ t]
      exact skip_held _ _ _ _ _ _ e

#print axioms lift_term_at
end Numeric
end StockSponsor.PRA.Delayed
