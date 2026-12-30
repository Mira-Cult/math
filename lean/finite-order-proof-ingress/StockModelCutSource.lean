import StockModelSourceGrammar
import StockSponsorPRAResidual

/-! In an arbitrary model, invert an actual admitted original Cut
before entering any compiled interpreter. The two source children are
strictly earlier actual subwords, not recursively typed Lean Pf data. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutSource
open StockModelSourceGrammar (Parsed Slots SlotType vec proof_node exact_payload nth_payload_lower)
open StockStackGo (lit_eq)
open StockSponsorSourceWordCheck (Slot Kind clauses)
open StockSponsorOriginalRawProof (provesPR)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def cutWord (A L R : M) : M := consN (lit 8) (vec [A,L,R])

theorem menu :
    StockModelSourceGrammar.pickModel (lit 8 : M) (clauses .proof) =
      some [.child .formula,.child .proof,.child .proof] := by
  simp (config := {decide := true}) only [clauses,StockModelSourceGrammar.pickModel,lit_eq,ite_false,ite_true]

theorem field_cut (A L R : M) :
    StockWordFields.nth (vec [A,L,R]) 0 = A ∧
    StockWordFields.nth (vec [A,L,R]) 1 = L ∧
    StockWordFields.nth (vec [A,L,R]) 2 = R := by
  simp [vec,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]

theorem cut_fields (A L R : M) (ok : Parsed .proof (cutWord A L R)) :
    Parsed .formula A ∧ Parsed .proof L ∧ Parsed .proof R ∧
    S L ≤ₚ cutWord A L R ∧ S R ≤ₚ cutWord A L R := by
  have q := (proof_node (lit 8) (vec [A,L,R])).mp ok
  rw [menu] at q
  have f := field_cut A L R
  change at1 StockIndexedUnifiedPRRawRoles.lenPR (vec [A,L,R]) = lit 3 ∧
    Parsed .formula (StockWordFields.nth (vec [A,L,R]) 0) ∧
    Parsed .proof (StockWordFields.nth (vec [A,L,R]) 1) ∧
    Parsed .proof (StockWordFields.nth (vec [A,L,R]) 2) ∧ True at q
  rw [f.1,f.2.1,f.2.2] at q
  have l := nth_payload_lower (lit 8) (vec [A,L,R]) 1
  have r := nth_payload_lower (lit 8) (vec [A,L,R]) 2
  rw [f.2.1] at l
  rw [f.2.2] at r
  exact ⟨q.2.1,q.2.2.1,q.2.2.2.1,l,r⟩

theorem parsed_cut (p : M) (parse : Parsed .proof p) (tag : head p = lit 8) :
    ∃ A L R, p = cutWord A L R ∧ Parsed .formula A ∧ Parsed .proof L ∧ Parsed .proof R ∧
      S L ≤ₚ p ∧ S R ≤ₚ p := by
  have nz : p ≠ Z := fun e => StockModelSourceGrammar.cannot_zero (e ▸ parse)
  have x : Parsed .proof (consN (head p) (tail p)) := (StockPairRaw.cons_eta p nz).symm ▸ parse
  have q := (proof_node (head p) (tail p)).mp x
  rw [tag,menu] at q
  obtain ⟨xs,w,hxs⟩ := exact_payload 3 (tail p) q.1
  rcases xs with _ | ⟨A, xs⟩
  · cases w
  rcases xs with _ | ⟨L, xs⟩
  · cases w
  rcases xs with _ | ⟨R, xs⟩
  · cases w
  cases xs with
  | nil =>
    have eq : p = cutWord A L R := by
      unfold cutWord
      rw [hxs,← tag,StockPairRaw.cons_eta p nz]
    refine ⟨A,L,R,eq,?_⟩
    rw [eq]
    exact cut_fields _ _ _ (eq ▸ parse)
  | cons _ _ => simp at w

theorem actual_cut (p : M) (ok : at1 provesPR p = O) (tag : head p = lit 8) :
    ∃ A L R, p = cutWord A L R ∧ Parsed .formula A ∧ Parsed .proof L ∧ Parsed .proof R ∧
      S L ≤ₚ p ∧ S R ≤ₚ p :=
  parsed_cut p ((StockSponsor.PRA.provesPR_iff p).mp ok).1 tag

#print axioms parsed_cut
#print axioms actual_cut
end Aperture.PRA.StockModelCutSource

