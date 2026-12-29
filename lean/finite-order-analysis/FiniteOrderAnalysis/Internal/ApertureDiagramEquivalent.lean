import FiniteOrderAnalysis.Internal.ApertureDiagramExact
import FiniteOrderAnalysis.Internal.ApertureDiagramCofinal

/-! For the exact history checker, failure of cofinality is equivalent
to a tail of possibly different diagram counterexamples. The alternate
label problem is a separate equivalence. -/
namespace Aperture.Names
open Bridge Formula Z3Source Z3Source.Diagram Descent

theorem iffHistory (d : Nat) :
    (∃ p, Code.Proved d p) ↔ ∀ M : Henkin 3, Terminates M (Code.program d) :=
  iffStock _ (show 2 ≤ 3 by decide)

theorem iffCofinal : Code.CofinalProofs ↔ Often := by
  refine ⟨?_,cofinal⟩
  intro h n
  obtain ⟨d,g,p⟩ := h n
  exact ⟨d,g,(iffHistory d).mp p⟩

theorem iffEach : Code.EachProof ↔ ∀ d, ∀ M : Henkin 3, Terminates M (Code.program d) :=
  forall_congr' iffHistory

theorem missesTail : (¬Code.CofinalProofs) ↔
    ∃ n, ∀ d ≥ n, ∃ M : Henkin 3, ∃ G, Chain M (Code.program d) G := by
  constructor
  · intro h
    obtain ⟨n,x⟩ := Classical.not_forall.mp h
    exact ⟨n,fun d g => (missing _ (show 2 ≤ 3 by decide)).mp (fun q => x ⟨d,g,q⟩)⟩
  · rintro ⟨n,h⟩ u
    obtain ⟨d,g,p⟩ := u n
    exact (missing _ (show 2 ≤ 3 by decide)).mpr (h d g) p

theorem iffInternal : Internal formula ↔ ∀ d, Nonempty (Price 3 (Q true d)) := by
  refine ⟨?_,internal⟩
  intro h d
  obtain ⟨e,code,drops⟩ := h d
  exact ⟨⟨e.code,e.order,code,e.same,drops,
    (iffStock _ (show 2 ≤ 3 by decide)).mp ⟨e.proof,e.checked⟩⟩⟩

end Aperture.Names
