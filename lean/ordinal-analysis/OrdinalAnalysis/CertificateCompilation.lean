import OrdinalAnalysis.Capability.Derivation
import OrdinalAnalysis.Capability.Reduction

/-! Search terms · certificate compiler | source checker | fragment inclusion

Proof translation is total on trees but only constrained on accepted
inputs. Use the source checker for rejection, independently of any
extra axioms the target may admit. -/
set_option autoImplicit false
namespace OrdinalAnalysis.Capability.Derivation.SyntacticProofTranslation

variable {S T U : Calculus} {f : S.Judgment → T.Judgment}
  (r : SyntacticProofTranslation S T f)

def thenTranslate {g : T.Judgment → U.Judgment} (s : SyntacticProofTranslation T U g) :
    SyntacticProofTranslation S U (g ∘ f) where
  transform p j := s.transform (r.transform p j) (f j)
  sound p j h := s.sound _ _ (r.sound p j h)

def transformation (j : S.Judgment) :
    Capability.Derivation.ProofTransformation S.Proof T.Proof
      (fun p => S.accepts p j) (fun q => T.accepts q (f j)) :=
  ⟨fun p => r.transform p j, fun p => r.sound p j⟩

include r in
theorem proofExists :
    Capability.Derivation.ProofExistence (S.Proof × S.Judgment) T.Proof
      (fun x => S.accepts x.1 x.2) (fun x q => T.accepts q (f x.2)) :=
  ⟨fun x h => ⟨r.transform x.1 x.2, r.sound x.1 x.2 h⟩⟩

/-- An optional output with exact domain. The target must accept it
for the translation of the given judgment, even for many-to-one maps. -/
def checkedCompiler (e : CheckerExact S) :
    CheckedCompiler (S.Proof × S.Judgment) (fun _ => T.Proof)
      (fun x => S.accepts x.1 x.2) (fun x q => T.accepts q (f x.2)) where
  compile x := if S.checks x.1 x.2 then some (r.transform x.1 x.2) else none
  exact x := by
    have h : S.checks x.1 x.2 = true ↔ S.accepts x.1 x.2 :=
      ⟨e.sound _ _, e.complete _ _⟩
    rw [← h]
    cases S.checks x.1 x.2 <;> simp
  sound x q h := by
    split at h
    · cases h
      exact r.sound _ _ (e.sound _ _ ‹_›)
    · contradiction

end OrdinalAnalysis.Capability.Derivation.SyntacticProofTranslation
