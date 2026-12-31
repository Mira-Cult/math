import ParameterFreeReaders.BuchholzIDSourceRowInterpretation
import ParameterFreeReaders.BuchholzIDCandidateND
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID
variable {B : Bank} {truth : Nat → List Nat → Bool} {Γ Δ : Sequent}
@[simp] theorem StandardProof.leastAllowed_cast (a : Nat → Bool)
    (d : StandardProof B truth Γ) (h : Γ = Δ) :
    (h ▸ d).leastAllowed a = d.leastAllowed a := by cases h; rfl

@[simp] theorem StandardProof.leastAllowed_castType (a : Nat → Bool)
    (d : StandardProof B truth Γ) (h : Γ = Δ) :
    (cast (congrArg (StandardProof B truth) h) d).leastAllowed a = d.leastAllowed a := by cases h; rfl

@[simp] theorem StandardProof.leastAllowed_castAny (a : Nat → Bool)
    (d : StandardProof B truth Γ) (h : StandardProof B truth Γ = StandardProof B truth Δ)
    (e : Γ = Δ) : (cast h d).leastAllowed a = d.leastAllowed a := by
  cases e; rfl

attribute [local simp] StandardProof.leastAllowed_cast StandardProof.leastAllowed
@[simp] theorem Formula.negAtSafety (p : Formula) (t : NTerm) : (p.at t).neg=p.neg.at t := by simp [Formula.at,Formula.neg_subst]
namespace Candidates.ND
open _root_.ParameterFreeReaders.Buchholz.ID.ND (mergeDisj implicationApply universalApply)
variable (a : Nat → Bool)
@[simp] theorem hyp_safe {p : Formula} (h : p ∈ Γ) :
    (hyp (B:=B) (truth:=truth) h).leastAllowed a = true := by simp [hyp]

end Candidates.ND
end ParameterFreeReaders.Buchholz.ID
