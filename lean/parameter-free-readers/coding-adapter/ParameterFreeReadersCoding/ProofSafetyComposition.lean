import ParameterFreeReadersCoding.ProofSafetyRuntime
import ParameterFreeReadersCoding.ProofSafetyEquality
import ParameterFreeReadersCoding.AppCandidateRule
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2048
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives)
attribute [local simp] instRename compRename PRSource.graphRename
@[local simp] theorem evalRenameSafety (s : RuntimeSymbols) (t e k : NTerm) (r : Nat→Nat) :
    (evalOK s t e k).rename r=evalOK s (t.rename r) (e.rename r) (k.rename r) := by
  rw [Formula.rename_as_subst,evalOK_subst]
  rfl
attribute [local simp] retOK_rename
variable {B : Bank} {truth : Nat→List Nat→Bool}
theorem discharge_safe {Γ : Sequent} {q : Formula} (as : Sequent)
    (d : Derives B truth (as++Γ) q) (h : ∀ a∈as,Derives B truth Γ a)
    (allow : Nat→Bool) (hd : d.leastAllowed allow=true)
    (hh : ∀ a ha,(h a ha).leastAllowed allow=true) :
    (discharge as d h).leastAllowed allow=true := by
  induction as with
  | nil=>exact hd
  | cons a as ih=>
    simp only [discharge]
    apply ih
    · simp [StandardProof.leastAllowed, hd, hh]
    · intro a ha; exact hh a _
attribute [simp] discharge_safe
derive_safety useSequent
attribute [simp] useSequent_safe
derive_safety withGraph
attribute [simp] withGraph_safe
derive_safety useBack
attribute [simp] useBack_safe
end ParameterFreeReaders.Buchholz.ID.Candidates
