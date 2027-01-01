import PrimitiveDescent.Internal.PRDescentReviewRead
import NativeProofReaderRuntime

namespace NativeQuery.NativeCertificateSearch
open Z3Source Aperture.Bridge Aperture.Formula
open Aperture.Tier.Source.Target
open Aperture.Graded.PrimitiveDescent.Walk (proof)
open DescentReview.Read (getPf pf_ok)

def decodedProof (j : Nat) : Pf := getPf (j+1) j

def Accepts (k : Nat) (p : PR 2) (j : Nat) : Prop :=
  infer (Ctx.empty k) (decodedProof j) = some ⟨[],[WO (formula p)]⟩

instance (k : Nat) (p : PR 2) (j : Nat) : Decidable (Accepts k p j) :=
  inferInstanceAs (Decidable (_ = _))

theorem enumerated {k : Nat} {p : PR 2}
    (h : ∃ f : Pf, infer (Ctx.empty k) f = some ⟨[],[WO (formula p)]⟩) :
    ∃ j, Accepts k p j := by
  obtain ⟨f,hf⟩ := h
  exact ⟨proof f,by unfold Accepts decodedProof; rw [pf_ok _ _ (Nat.lt_succ_self _)]; exact hf⟩

/-- The bound is only in the termination proof. No witness of existential
proof existence is extracted as runtime data: the actual loop tests each
numerical proof code in order, returning the first admitted derivation
of the exact sentence. -/
def searchFrom (k : Nat) (p : PR 2) (h : ∃ j, Accepts k p j)
    (i : Nat) (hi : i≤Classical.choose h) :
    {f : Pf // infer (Ctx.empty k) f=some ⟨[],[WO (formula p)]⟩} :=
  if e : Accepts k p i then ⟨decodedProof i,e⟩
  else searchFrom k p h (i+1) (by
    have hw := Classical.choose_spec h
    have ne : i ≠ Classical.choose h := fun he => e (he ▸ hw)
    omega)
termination_by Classical.choose h-i
decreasing_by
  have hw := Classical.choose_spec h
  have ne : i ≠ Classical.choose h := fun he => ‹¬Accepts k p i› (he ▸ hw)
  omega

def search (k : Nat) (p : PR 2)
    (h : ∃ f : Pf, infer (Ctx.empty k) f=some ⟨[],[WO (formula p)]⟩) : Input k :=
  let f := searchFrom k p (enumerated h) 0 (Nat.zero_le _)
  ⟨p,f.1,f.2⟩

theorem searchCode (k : Nat) (p : PR 2)
    (h : ∃ f : Pf, infer (Ctx.empty k) f=some ⟨[],[WO (formula p)]⟩) :
    (search k p h).code = p := rfl

def effectiveReader (k : Nat) (p : PR 2)
    (h : ∃ f : Pf, infer (Ctx.empty k) f=some ⟨[],[WO (formula p)]⟩) :=
  NativeQuery.NativeChronologicalOracle.proofReader (search k p h)

#print axioms searchFrom
#print axioms effectiveReader
end NativeQuery.NativeCertificateSearch

namespace NativeQuery.RecursiveCertificateSearch
open NativeQuery.NativeCertificateSearch Z3Source Aperture.Bridge
theorem searchFromExact (k : Nat) (p : PR 2) (h : ∃ j, Accepts k p j)
    (j : Nat) (hj : Accepts k p j) (least : ∀ i<j, ¬Accepts k p i)
    (i : Nat) (hi : i≤j) (bound : i≤Classical.choose h) :
    (searchFrom k p h i bound).val=decodedProof j := by
  have hbound : j≤Classical.choose h := by
    by_cases e : j≤Classical.choose h
    · exact e
    · exact False.elim (least _ (by omega) (Classical.choose_spec h))
  have aux (d : Nat) : ∀ (i : Nat) (hi : i≤Classical.choose h), i+d=j →
      (searchFrom k p h i hi).val=decodedProof j := by
    induction d with
    | zero =>
      intro i hi e
      have eq : i=j := by omega
      subst i
      rw [searchFrom]
      simp [hj]
    | succ d ih =>
      intro i hi e
      have no : ¬Accepts k p i := least _ (by omega)
      rw [searchFrom]
      simp only [dite_eq_right no]
      exact ih (i+1) (by omega) (by omega)
  exact aux (j-i) i bound (by omega)

end NativeQuery.RecursiveCertificateSearch
