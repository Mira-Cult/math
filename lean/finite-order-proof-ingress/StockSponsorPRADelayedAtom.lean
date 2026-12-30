import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedRead

/-!
**Search terms** · nominal scope preservation | arbitrary indexed lookup | packed descent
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



open StockD4NominalSourceLegal (nominalScope cons_iff)

theorem pair_drop {a b i j : M} (h : a <ₚ b) (k : i ≤ₚ j) :
    pairN a i <ₚ pairN b j := by
  have l : S (a ⊕ₚ i) ≤ₚ b ⊕ₚ j := by
    rw [← addSucc]
    exact leTrans (leAddRight h _) (leAddLeft _ k)
  have t := triMono l
  rw [triS] at t
  unfold pairN LTh
  rw [← addSucc]
  exact leTrans (leAddRight (leTrans (leSucc (leParts _ _)) t) _) (leAddLeft _ k)

def atom (s v : M) := v = ePM s (fieldM v 2)

theorem read_atom (b s i : M) (h : at1 nominalScope b = O) :
    atom s (readName b s i) := by
  let good := fun w : M => at1 nominalScope (F w) = O → atom s (readName (F w) s (G w))
  have all : ∀ w, good w := by
    apply strongQF
    · unfold good atom readName entries rows foldrM F G ePM node2M fieldM consN pairN tri
      pra_matrix
    intro w ih
    obtain ⟨b,i,rfl⟩ : ∃ b i, w = pairN b i := ⟨_,_,(StockPairRaw.pair_eta _).symm⟩
    unfold good at *
    rw [fstPair,sndPair]
    intro legal
    by_cases e : b = Z
    · rw [e,read_empty]
      unfold atom ePM
      rw [fieldM_node2_2]
    obtain ⟨t,a,r,rfl⟩ : ∃ t a r, b = consN (pairN t a) r :=
      ⟨_,_,_,by rw [StockPairRaw.pair_eta,cons_eta _ e]⟩
    obtain ⟨ha,hr⟩ := (cons_iff _ _ _).mp legal
    have rec' (j : M) (le : j ≤ₚ i) : atom s (readName r s j) := by
      have q := ih (pairN r j) (pair_drop (consGrows _ _) le)
      rw [fstPair,sndPair] at q
      exact q hr
    by_cases eq : t = s
    · subst t
      by_cases z : i = Z
      · rw [z,read_head]; exact ha
      rw [← pos z,read_tail]
      apply rec'
      exact leTrans (leStep _) (by rw [pos z]; exact subSelf _)
    · rw [read_skip _ _ _ _ _ eq]
      exact rec' i (subSelf _)
  have a := all (pairN b i)
  unfold good at a
  rw [fstPair,sndPair] at a
  exact a h

#print axioms read_atom
end Numeric
end StockSponsor.PRA.Delayed
