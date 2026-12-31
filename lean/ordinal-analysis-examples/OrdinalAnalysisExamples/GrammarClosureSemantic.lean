import OrdinalAnalysisExamples.ListingRecords

/-! The well-ordering and rank part of the uniform-grammar obstruction.
The additional internal use of induction, and the derivation that the
sum is certified by the source theory, is not supplied by this module. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
namespace OrdinalProperties.Listing
open Ordinal Order

/-- A monotone sequence of numerical block indices has a minimum in its
range and is constant thereafter.  The proof is stated for any carrier
with the relevant least-range principle, to isolate precisely the
model-semantic ingredient of the source-theory argument. -/
theorem stableIndex {M : Type} {le : M → M → Prop} (f : M → M)
    (antisymm : ∀ {a b}, le a b → le b a → a=b)
    (decreasing : ∀ i j, le i j → le (f j) (f i))
    (leastRange : ∃ i, ∀ j, le (f i) (f j)) :
    ∃ i, ∀ j, le i j → f j=f i := by
  obtain ⟨i,least⟩ := leastRange
  exact ⟨i,fun j ij => antisymm (decreasing i j ij) (least j)⟩

/-- The actual recorded ordered sum bounds every admitted component.
When the same recorded sum has a certificate in the theory (distinct
from the externally-verified order), the nonattainment theorem bounds
its type strictly below the analysis ceiling. -/
theorem recordedGrammarBound (T : Certificates) (R : RecordSystem T)
    (sound : ∀ p, T.accepted p=true → IsWellOrder (T.Carrier p) (T.before p))
    (Λ : Ordinal.{0}) :
    letI := listingWellOrder T sound
    letI := (recordIso R).toRelEmbedding.isWellOrder
    type (rawBefore R) < Λ →
      (⨆ p : {p // T.accepted p=true}, @type (T.Carrier p.val) (T.before p.val) (sound _ p.property)) < Λ := by
  letI := listingWellOrder T sound
  letI := (recordIso R).toRelEmbedding.isWellOrder
  intro bound
  have sumEq := (recordIso R).ordinalType_congr
  rw [sumEq] at bound
  apply lt_of_le_of_lt _ bound
  apply Ordinal.iSup_le
  intro p
  letI := sound p.val p.property
  let e : T.before p.val ↪r T.listingBefore :=
    ⟨⟨T.embed p.val p.property,fun a b eq => by
      have v := congrArg (fun x : T.Listing => x.val.2) eq
      exact Subtype.ext (by simpa [Certificates.embed] using v)⟩,
      fun {a b} => T.embedExact p.val p.property a b⟩
  exact e.ordinal_type_le

#print axioms stableIndex
#print axioms recordedGrammarBound
end OrdinalProperties.Listing
