import StockModelSourceGrammar
import StockSponsorPRACoding

/-! Source-only exact raw canonical q24 parser inversion in any PRA
model, with no provider, target translation or historical runtime imports. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed.ExtGrammar
open Aperture.PRA
open Aperture.PRA.StockPairRaw (cons_eta)
open StockSponsor.PRA (fieldM fieldM_cons_succ fieldM_cons_zero)
open StockModelSourceGrammar (Parsed cannot_zero proof_node pickModel exact_payload vec)
open StockSponsorSourceWordCheck (clauses)

variable {M : Type} [Ops M] [Model M]

theorem authoredPayload {p : M} (parsed : Parsed .proof p)
    (tag : Aperture.PRA.head p = lit 24) :
    ∃ s : M, p = consN (lit 24) (consN s Z) ∧ fieldM p 1 = s := by
  have nz : p ≠ Z := fun e => cannot_zero (e ▸ parsed)
  have m := (proof_node _ _).mp
    (show Parsed .proof (consN (Aperture.PRA.head p) (tail p))
      from (cons_eta p nz).symm ▸ parsed)
  rw [tag] at m
  simp (config := {decide := true}) only [clauses, pickModel, StockStackGo.lit_eq,
    ite_false, ite_true] at m
  obtain ⟨xs,size,last⟩ := exact_payload 1 (tail p) m.1
  cases xs with
  | nil => simp at size
  | cons s rest =>
    cases rest with
    | nil =>
      change consN s Z = tail p at last
      have exactP : p = consN (lit 24) (consN s Z) := by
        calc
          p = consN (Aperture.PRA.head p) (tail p) := (cons_eta p nz).symm
          _ = _ := by rw [tag, ← last]
      exact ⟨s,exactP,by rw [exactP,fieldM_cons_succ _ _ 0,fieldM_cons_zero]⟩
    | cons v rest => simp at size

#print axioms authoredPayload
end StockSponsor.PRA.Delayed.ExtGrammar
