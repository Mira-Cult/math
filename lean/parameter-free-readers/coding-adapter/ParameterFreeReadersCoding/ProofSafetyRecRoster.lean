import ParameterFreeReadersCoding.ProofSafetyRecLoop
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives)
variable {B : Bank} {truth : Nat→List Nat→Bool} {Γ ps : Sequent}
def DerivationRoster.leastAllowed (allow : Nat→Bool) {ps : Sequent} : DerivationRoster B truth Γ ps → Bool
  | .nil=>true
  | .cons d ds=>d.leastAllowed allow && ds.leastAllowed allow

theorem DerivationRoster.get_safe (r : DerivationRoster B truth Γ ps) (q : Formula) (h : q∈ps)
    (allow : Nat→Bool) (hr : r.leastAllowed allow=true) :
    (r.get q h).leastAllowed allow=true := by
  induction r with
  | nil=>contradiction
  | cons d ds ih=>
    have hBoth : d.leastAllowed allow=true ∧ ds.leastAllowed allow=true := by simpa [DerivationRoster.leastAllowed] using hr
    simp only [DerivationRoster.get]
    split
    · rename_i e; subst q
      exact hBoth.1
    · apply ih
      exact hBoth.2
attribute [simp] DerivationRoster.get_safe

theorem useRoster_safe {q : Formula}
    (d : StandardProof B truth (q::ps.map Formula.neg)) (r : DerivationRoster B truth Γ ps)
    (allow : Nat→Bool) (hd : d.leastAllowed allow=true) (hr : r.leastAllowed allow=true) :
    (useRoster d r).leastAllowed allow=true :=
  useSequent_safe _ _ _ _ hd (fun a ha=>r.get_safe a ha _ hr)
attribute [simp] useRoster_safe
end ParameterFreeReaders.Buchholz.ID.Candidates
