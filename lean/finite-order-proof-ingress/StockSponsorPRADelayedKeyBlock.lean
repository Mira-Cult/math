import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedEigenFormula

/-!
**Search terms** · guardKey membership | sort block | roster depth | de Bruijn index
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

namespace Roster
open Static (Rep)

open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockModelOrderedCat (size len_map)
open StockRawAppend (app app_cons app_zero)
open Numeric (mergeList merge_eval)
open Static (binary)
variable {X : Type} {u : X → Nat} {c : X → Z3Source.Ctx}

theorem mem_append (a X Y : M) : memM a (app X Y) = O ↔ memM a X = O ∨ memM a Y = O := by
  let l := fun w => memM a (app w Y) = O
  let r := fun w => memM a w = O ∨ memM a Y = O
  have all : ∀ w, (l w → r w) ∧ (r w → l w) := by
    apply strongQF
    · unfold l r app memM; pra_matrix
    intro w ih
    by_cases z : w = Z
    · unfold l r
      rw [z,app_zero,memM_Z]
      exact ⟨Or.inr,fun h => h.elim (fun e => False.elim (Equations.nz _ e.symm)) id⟩
    obtain ⟨x,t,rfl⟩ : ∃ x t, w = consN x t := ⟨_,_,(cons_eta w z).symm⟩
    have sub := ih t (consGrows _ _)
    unfold l r
    rw [app_cons,memM_cons,memM_cons]
    split
    · exact ⟨fun _ => .inl rfl,fun _ => rfl⟩
    exact sub
  exact ⟨(all X).1,(all X).2⟩

theorem in_range (i n : M) : memM i (indices n) = O ↔ i <ₚ n := by
  constructor
  · intro h
    obtain ⟨lo,hit⟩ := firstSlot_hit h
    change _ <ₚ size _ at lo
    rw [indices_size] at lo
    rw [indices_at _ _ lo] at hit
    exact hit ▸ lo
  intro h
  have lt : i <ₚ size (indices n) := by rw [indices_size]; exact h
  have e := Anchored.original_membership lt
  rwa [indices_at _ _ h] at e

def keyPair : PR 2 := pair (.proj 1) (.proj 0)
def block (j n : M) := at2 (mapVec keyPair) (indices n) j

theorem key_pair (i j : M) : at2 keyPair i j = pairN j i := by
  unfold keyPair at2
  rw [pairE,Equations.proj,Equations.proj]; rfl

theorem member_block (t i j n : M) :
    memM (pairN t i) (block j n) = O ↔ t = j ∧ i <ₚ n := by
  have sz : size (block j n) = n := (len_map ..).trans (indices_size _)
  have entry (k : M) (lt : k <ₚ n) : valAtM k (block j n) = pairN j k := by
    have lo : k <ₚ size (indices n) := by rw [indices_size]; exact lt
    erw [block,Anchored.mapAt_lookup keyPair j lo,indices_at _ _ lt,key_pair]
  constructor
  · intro h
    obtain ⟨lo,hit⟩ := firstSlot_hit h
    change _ <ₚ size _ at lo
    rw [sz] at lo
    rw [entry _ lo] at hit
    have a := congrArg F hit
    have b := congrArg G hit
    rw [fstPair,fstPair] at a
    rw [sndPair,sndPair] at b
    exact ⟨a.symm,b ▸ lo⟩
  rintro ⟨rfl,lt⟩
  have lo : i <ₚ size (block t n) := by rw [sz]; exact lt
  have h := Anchored.original_membership lo
  rwa [entry _ lt] at h

#print axioms member_block
#print axioms mem_append
end Roster
end StockSponsor.PRA.Delayed
