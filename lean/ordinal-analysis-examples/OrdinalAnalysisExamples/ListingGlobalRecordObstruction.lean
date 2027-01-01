import OrdinalAnalysisExamples.ListingRecords

/-! A global interpreter prefix is strictly stronger than a per-certificate
record for a fixed program. A PR generator of global records even for a
single fixed block would make the entire uniform interpreter PR. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Listing
open OrdinalProperties.RecursivePresentation

theorem globalRecordBoundLarge (p i : Nat) : i < recordBound p (i+1) := by
  unfold recordBound
  have h₀ : i+1 ≤ max p (bound (i+1)) := by
    have h := boundMembership (i+1)
    exact Nat.le_trans (by omega : i+1 ≤ bound (i+1)) (Nat.le_max_right _ _)
  have h₁ : i+1 ≤ max p (bound (i+1))+1 := by omega
  have h₂ := Nat.le_mul_of_pos_right (max p (bound (i+1))+1) (by omega : 0<max p (bound (i+1))+1)
  omega

theorem uniformPrimitiveOfSingleBlock {T : Certificates} (R : RecordSystem T)
    (p : Nat) (stage : Nat→Nat) (hp : Primrec stage)
    (valid : ∀ n, R.valid (recordBound p n) (stage n)=true) :
    Primrec (uniformTest T) := by
  have b : Primrec (fun i => recordBound p (i+1)) :=
    recordBoundPR.comp (Primrec.const p) Primrec.succ
  have t : Primrec (fun i => stage (i+1)) := hp.comp Primrec.succ
  have q := R.lookupPR.comp (Primrec₂.natPair.comp b t) Primrec.id
  apply Primrec.of_eq q
  intro i
  exact R.correct _ _ _ (valid (i+1)) (globalRecordBoundLarge p i)

theorem noPrimitiveGlobalRecords {T : Certificates} (R : RecordSystem T)
    (nonPR : ¬Primrec (uniformTest T)) (p : Nat) :
    ¬ ∃ stage : Nat→Nat, Primrec stage ∧ ∀ n, R.valid (recordBound p n) (stage n)=true := by
  rintro ⟨s,h,v⟩
  exact nonPR (uniformPrimitiveOfSingleBlock R p s h v)

#print axioms uniformPrimitiveOfSingleBlock
#print axioms noPrimitiveGlobalRecords
end OrdinalProperties.Listing
