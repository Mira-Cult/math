import StockSponsorPRARecodeProof

/-!
**Search terms** · parsed premise catalogue | native canonical payloads | Stock source rule fields
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

namespace StockSponsor.PRA.Recode
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair constant eqIf)
open Aperture.PRA
open Aperture.PRA.Finite
open Aperture.PRA.Finite.Printer (nodeN)
open StockModelSourceGrammar (Parsed)
open StockIndexedUnifiedPRArithmetic (field)
variable {M : Type} [Ops M] [Model M]

open Aperture.PRA.Finite.Checker
open StockWordFields (nth)
open StockD4SourceHeight (left right holds catalogue)
open StockModelSourceGrammar (Slots SlotType cannot_zero)
open StockSponsorSourceWordCheck (clauses Slot)
open Delayed.Template (field_nth)

def operands (j : Nat) := ((clauses .proof)[j]?.map Prod.snd).getD []

theorem lookupOperands : (clauses .proof).all (fun r => decide (operands r.1 = r.2)) = true := by
  decide

theorem cases29 (j : Nat) (h : j < 29) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
    j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨
    j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 := by omega

theorem tagOf {p : M} (ok : Parsed .proof p) : ∃ j, Aperture.PRA.head p = lit j ∧ j < 29 := by
  obtain ⟨j,ls,xs,mem,_,e,_⟩ := StockModelSourceGrammar.original_proof_case p ok
  have h := of_decide_eq_true ((List.all_eq_true).mp catalogue (j,ls) mem)
  exact ⟨j,by rw [e,headCons],h.1⟩

omit [Model M] in
theorem slotsShift (w : M) (i : Nat) (ls : List Slot) :
    Slots (Aperture.PRA.tail w) i ls → Slots w (i+1) ls := by
  induction ls generalizing i with
  | nil => exact id
  | cons x xs ih =>
    rw [Slots,Slots,StockD4SourceHeight.nth_tail]
    exact fun h => ⟨h.1,ih _ h.2⟩

theorem fieldsOf {p : M} {j : Nat} (ok : Parsed .proof p) (tag : Aperture.PRA.head p = lit j) :
    Slots p 1 (operands j) := by
  obtain ⟨k,ls,xs,mem,_,e,h⟩ := StockModelSourceGrammar.original_proof_case p ok
  have he : k = j := lit_inj (by rw [← tag,e,headCons])
  subst k
  have hr : operands j = ls := of_decide_eq_true ((List.all_eq_true).mp lookupOperands (j,ls) mem)
  rw [hr]
  apply slotsShift _ 0
  rw [e,tailCons]
  exact h

theorem canonicalAx {a : M} (h : a <ₚ lit 6) : normA a = a := by
  have e : a ≤ₚ lit 5 := lePred h
  rcases ltOrEq e with l|rfl
  · exact Exec.small l _ _
  · exact Exec.large (leR _) _ _

theorem canonicalData (p : M) (j : Nat) (bound : j < 29)
    (hs : Slots p 1 (operands j)) : dataN (j+1) (dataAt j p) = dataAt j p := by
  rcases cases29 j bound with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    first | rfl | skip
  all_goals
    simp only [operands,clauses,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.map_some,Option.getD_some,Slots,SlotType,Nat.reduceAdd] at hs
    simp only [dataAt,dataN,Nat.reduceAdd,fstPair,sndPair]
  all_goals
    repeat first
      | exact canonicalForm _ hs.1
      | exact canonicalAx hs.1
      | rw [canonicalForm _ hs.2.1]
      | rw [canonicalTerm hs.2.1]
      | rw [canonicalTerm hs.2.2.1]
      | rw [canonicalForm _ hs.2.2.2.1]
      | rw [canonicalSeq hs.2.2.1]

theorem childCatalog : ∀ j : Fin 29,
    holds (operands j) (left j) ∧ holds (operands j) (right j) ∧
    (3 ≤ j.val+1 ∧ j.val+1 < 24 ↔ left j ≠ none) ∧
    (Aperture.Graded.PrimitiveDescent.Walk.Binary (j.val+1) ↔ right j ≠ none) := by decide

theorem fieldSmall {p : M} (nz : p ≠ Z) (i : Nat) : nth p i <ₚ p := by
  rw [← field_nth]
  exact fieldM_lt_any nz i

omit [Model M] in
theorem childParsed {p : M} {j i : Nat} (hs : Slots p 1 (operands j))
    (h : holds (operands j) (some i)) : Parsed .proof (nth p i) := by
  have a := StockModelCompilerMenu.slot_owned p 1 _ hs (i-1) h.2
  have e := h.1
  rw [show 1 + (i-1) = i by omega] at a
  exact a

theorem nativeShape : ∀ p : M, Parsed .proof p → recognized (pf p) := by
  apply Delayed.strongQF
  · unfold Parsed recognized pf; pra_matrix
  intro p ih ok
  obtain ⟨j,tag,b⟩ := tagOf ok
  have nz : p ≠ Z := fun h => cannot_zero (h ▸ ok)
  have hs := fieldsOf ok tag
  have valid (o : Option Nat) (h : holds (operands j) o) (q : Prop) [Decidable q]
      (e : q ↔ o ≠ none) : if q then recognized (kid p o) else Z = kid p o := by
    cases o with
    | none => rw [ite_eq_right (fun a => (e.mp a) rfl)]; rfl
    | some i =>
      rw [ite_eq_left (e.mpr (by simp))]
      exact ih _ (fieldSmall nz _) (childParsed hs h)
  rw [pfAt nz tag b,shape (by omega) (by omega)]
  obtain ⟨l,r,hl,hr⟩ := childCatalog ⟨j,b⟩
  exact ⟨canonicalData p j b hs,valid _ l _ hl,valid _ r _ hr⟩

#print axioms fieldsOf
#print axioms canonicalData
#print axioms nativeShape
end StockSponsor.PRA.Recode
