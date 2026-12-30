import StockSponsorPRADelayedClosingSlot
import StockSponsorPRADelayedAtom

/-!
**Search terms** · identity material | plug after closure | extended nominal environment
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

namespace Closing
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

open Static (shiftStep)
open StockIndexedUnifiedPRRawPlug (plugStep)

theorem shut_more (L d v a : M) (h : Named L) :
    plugM v d (shut L (S d) a) = shut (consN v L) d a := by
  let ok := fun x : M => plugM v (G x) (shut L (S (G x)) (F x)) =
    shut (consN v L) (G x) (F x)
  have all : ∀ x, ok x := by
    apply strongQF
    · unfold ok plugM shut F G consN pairN tri
      pra_matrix
    intro x ih
    obtain ⟨a,d,rfl⟩ : ∃ a d, x = pairN a d := ⟨_,_,(StockPairRaw.pair_eta _).symm⟩
    unfold ok at *
    rw [fstPair,sndPair]
    have sub (k : Nat) (low : 2 ≤ k) (tag : fieldM a 0 = lit k) :
        let go := fun t i => plugM v i (shut L (S i) t) = shut (consN v L) i t
        go (fieldM a 1) d ∧ go (fieldM a 2) d ∧ go (fieldM a 2) (S d) := by
      obtain ⟨f,g⟩ := fieldM_slack_M (w:=a) (by rw [tag]; exact Template.lit_le low)
      have rec' (b j : M) (l : S b <ₚ a) (r : j ≤ₚ O) := ih _ (combinedKey_M (d:=d) l r)
      have s := rec' _ _ f (leZ _)
      have t := rec' _ _ g (leZ _)
      have u := rec' _ _ g (leR _)
      simp only [fstPair,sndPair,O,addZ,addS] at s t u
      exact ⟨s,t,u⟩
    rw [shut_rec L (S d) a,shut_rec (consN v L) d a]
    by_cases c1 : fieldM a 0 = lit 1
    · rw [ite_eq_left c1,ite_eq_left c1,replace_more _ _ _ _ h]
    rw [ite_eq_right c1,ite_eq_right c1]
    by_cases c3 : fieldM a 0 = lit 3
    · have ⟨f,g,u⟩ := sub 3 (by decide) c3
      rw [ite_eq_left c3,ite_eq_left c3,Numeric.plug_succ,f]
    rw [ite_eq_right c3,ite_eq_right c3]
    by_cases c4 : fieldM a 0 = lit 4
    · have ⟨f,g,u⟩ := sub 4 (by decide) c4
      rw [ite_eq_left c4,ite_eq_left c4,Numeric.plug_add,f,g]
    rw [ite_eq_right c4,ite_eq_right c4]
    by_cases c5 : fieldM a 0 = lit 5
    · have ⟨f,g,u⟩ := sub 5 (by decide) c5
      rw [ite_eq_left c5,ite_eq_left c5,Numeric.plug_mul,f,g]
    rw [ite_eq_right c5,ite_eq_right c5]
    by_cases c6 : fieldM a 0 = lit 6
    · have ⟨f,g,u⟩ := sub 6 (by decide) c6
      rw [ite_eq_left c6,ite_eq_left c6,Numeric.plug_abs,u]
    rw [ite_eq_right c6,ite_eq_right c6]
    by_cases c8 : fieldM a 0 = lit 8
    · have ⟨f,g,u⟩ := sub 8 (by decide) c8
      rw [ite_eq_left c8,ite_eq_left c8,Numeric.plug_eq,f,g]
    rw [ite_eq_right c8,ite_eq_right c8]
    by_cases c9 : fieldM a 0 = lit 9
    · have ⟨f,g,u⟩ := sub 9 (by decide) c9
      rw [ite_eq_left c9,ite_eq_left c9,Numeric.plug_ap,f,g]
    rw [ite_eq_right c9,ite_eq_right c9]
    by_cases c10 : fieldM a 0 = lit 10
    · have ⟨f,g,u⟩ := sub 10 (by decide) c10
      rw [ite_eq_left c10,ite_eq_left c10,Numeric.plug_neg,f]
    rw [ite_eq_right c10,ite_eq_right c10]
    by_cases c11 : fieldM a 0 = lit 11
    · have ⟨f,g,u⟩ := sub 11 (by decide) c11
      rw [ite_eq_left c11,ite_eq_left c11,Numeric.plug_conj,f,g]
    rw [ite_eq_right c11,ite_eq_right c11]
    by_cases c12 : fieldM a 0 = lit 12
    · have ⟨f,g,u⟩ := sub 12 (by decide) c12
      rw [ite_eq_left c12,ite_eq_left c12,Numeric.plug_all,u]
    rw [ite_eq_right c12,ite_eq_right c12]
    rw [plugM_rec]
    simp only [c1,c3,c4,c5,c6,c8,c9,c10,c11,c12,ite_false]
  have r := all (pairN a d)
  unfold ok at r
  rwa [fstPair,sndPair] at r

#print axioms shut_more
end Closing
end StockSponsor.PRA.Delayed
