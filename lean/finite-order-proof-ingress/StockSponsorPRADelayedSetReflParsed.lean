import StockSponsorPRADelayedGrammar
import StockSponsorPRACells

/-! Canonical shape of genuine EqRefl source words in an arbitrary model.
The proof's type/term fields retain their original positions. It is a
grammar theorem, deliberately independent of proof inference or solver. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.PRA.Delayed.SetRefl
open Aperture.PRA
open StockModelSourceGrammar (Parsed Slots SlotType vec original_proof_case)
open StockSponsorSourceWordCheck (clauses Slot)
variable {M : Type} [Ops M] [Model M]

theorem catalogue :
    (clauses .proof).all (fun r => decide (r.1 = 26 → r.2 = [Slot.scalar,Slot.child .term])) = true := by
  decide

omit [Ops M] [Model M] in
private theorem list_two (xs : List M) (h : xs.length = 2) :
    ∃ x y, xs = [x,y] := by
  cases xs with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => simp at h
    | cons b r =>
      have hz : r.length = 0 := by simpa only [List.length_cons,Nat.succ.injEq] using h
      have hr := List.length_eq_zero_iff.mp hz
      exact ⟨a,b,by rw [hr]⟩

theorem term_payload (t : M) (h : Parsed .term t) :
    (∃ n : M, t = node1M 0 n ∧ Parsed .numeral n) ∨ (∃ s i : M, t = node2M 1 s i) := by
  obtain ⟨j,ls,xs,mem,len,shape,hp⟩ := StockModelSourceGrammar.syntax_case .term (by decide) t h
  simp only [clauses,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨n,rfl⟩ := List.length_eq_one_iff.mp len
    refine .inl ⟨n,shape,?_⟩
    have h := (show Parsed .numeral (StockWordFields.nth (consN n Z) 0) from hp.1)
    simpa only [StockWordFields.nth,StockWordFields.tailN,headCons] using h
  · obtain ⟨s,i,rfl⟩ := list_two _ len
    exact .inr ⟨s,i,shape⟩

theorem payload (p : M) (h : Parsed .proof p) (tag : Aperture.PRA.head p = lit 26) :
    ∃ s t : M, p = node2M 26 s t ∧ Parsed .term t := by
  obtain ⟨j,ls,xs,mem,len,shape,hp⟩ := original_proof_case p h
  have eq : j = 26 := StockStackGo.lit_eq.mp (by rw [shape,headCons] at tag; exact tag)
  have only : ls = [Slot.scalar,Slot.child .term] :=
    of_decide_eq_true ((List.all_eq_true.mp catalogue) _ mem) eq
  subst j
  subst ls
  obtain ⟨s,t,rfl⟩ := list_two _ len
  refine ⟨s,t,shape,?_⟩
  have h := hp.2.1
  change Parsed .term (StockWordFields.nth (consN s (consN t Z)) 1) at h
  simpa only [StockWordFields.nth,StockWordFields.tailN,tailCons,headCons] using h

#print axioms term_payload
#print axioms payload
end StockSponsor.PRA.Delayed.SetRefl
