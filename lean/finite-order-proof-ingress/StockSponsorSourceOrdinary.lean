import StockSponsorSourceRoofData
import GuardedSequentEditor.Occurrence.Envelope

/-! Unchanged exact binder roster on every genuine non-eigen source
cursor edge. No ordinary syntax selector may add an inherited name. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsorSourceOrdinary
open Z3Source
open StockTheoryLeafEnvelope (Cursor move moveWith)
open StockSponsorSourceRoofStep (sort)

set_option linter.unusedSimpArgs false in
theorem same {N M : Cursor} {i : Nat} (ordinary : sort N.proof = none)
    (h : move N i = some M) : M.binders = N.binders := by
  rcases N with ⟨c,p,t,z,bs⟩
  cases i with
  | zero =>
    cases z <;> simp [sort] at ordinary
    all_goals simp [move,moveWith] at h
    all_goals cases h; rfl
  | succ i =>
    cases i with
    | zero =>
      cases z <;> simp [sort] at ordinary
      all_goals simp [move,moveWith] at h
      all_goals cases h; rfl
    | succ i =>
      cases z <;> simp [sort] at ordinary
      all_goals simp [move,moveWith] at h

#print axioms same
end StockSponsorSourceOrdinary
