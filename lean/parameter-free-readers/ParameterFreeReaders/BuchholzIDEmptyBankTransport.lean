import ParameterFreeReaders.BuchholzIDSourceRowInterpretation
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID

/-- The pure ordinary logical/arithmetic source calculus uses no ID
operator axioms. Arbitrary row literals may still appear as free
predicate symbols; their fixed-point closure/leastness cannot be used. -/
def emptySourceBank : Bank := ⟨[],by simp⟩

/-- Exact structural bank extension from an empty source bank.
The two ID row rules are impossible at their actual source indices.
This preserves a concrete finite proof, rather than invoking any
completeness or ambient semantic premise. -/
def StandardProof.fromEmpty {truth : Nat→List Nat→Bool} {Γ : Sequent} (B : Bank) :
    StandardProof emptySourceBank truth Γ → StandardProof B truth Γ
  | .identity A=>.identity A
  | .arithmetic s args b h=>.arithmetic s args b h
  | .arithmeticClause Γ ha h=>.arithmeticClause Γ ha h
  | .openAxiom Γ ha h=>.openAxiom Γ ha h
  | .weaken h d=>.weaken h (d.fromEmpty B)
  | .conj Γ A C d f=>.conj Γ A C (d.fromEmpty B) (f.fromEmpty B)
  | .disj Γ A C r d=>.disj Γ A C r (d.fromEmpty B)
  | .all Γ A d=>.all Γ A (d.fromEmpty B)
  | .ex Γ A t d=>.ex Γ A t (d.fromEmpty B)
  | .cut Γ A d f=>.cut Γ A (d.fromEmpty B) (f.fromEmpty B)
  | .ind F t=>.ind F t
  | .closure _ _ _ hi _=>False.elim (by simp [emptySourceBank] at hi)
  | .least _ _ _ hi=>False.elim (by simp [emptySourceBank] at hi)

theorem StandardProof.fromEmpty_noLeast {truth : Nat→List Nat→Bool} {Γ : Sequent} (B : Bank)
    (d : StandardProof emptySourceBank truth Γ) (allow : Nat→Bool) : (d.fromEmpty B).leastAllowed allow=true := by
  induction d with
  | closure Γ i t hi d ih | least i F t hi=>simp [emptySourceBank] at hi
  | identity | arithmetic | arithmeticClause | openAxiom | ind=>rfl
  | weaken h d ih | all Γ A d ih | ex Γ A t d ih | disj Γ A D r d ih=>exact ih
  | conj Γ A D d e ihd ihe | cut Γ A d e ihd ihe=>simp [StandardProof.fromEmpty,StandardProof.leastAllowed,ihd,ihe]

#print axioms StandardProof.fromEmpty
#print axioms StandardProof.fromEmpty_noLeast
end ParameterFreeReaders.Buchholz.ID
