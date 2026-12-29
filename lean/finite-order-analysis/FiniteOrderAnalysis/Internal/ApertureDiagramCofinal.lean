import FiniteOrderAnalysis.Internal.ApertureDiagramSequence
import FiniteOrderAnalysis.Internal.ApertureCalibration

/-! Two different uses of term-model validity. In both cases the
conclusion of the bridge requires an actual accepted Pf. Neither
semantic premise is supplied by the external full-set theorem. -/
namespace Aperture.Names
open Bridge Formula Z3Source Z3Source.Diagram Descent

theorem history (d : Nat) (h : ∀ M : Henkin 3, Terminates M (Code.program d)) :
    ∃ q, Code.Proved d q := stock _ (Nat.le_refl _) h

def Often := ∀ n, ∃ d ≥ n, ∀ M : Henkin 3, Terminates M (Code.program d)

theorem cofinal (h : Often) : Code.CofinalProofs := by
  intro n
  obtain ⟨d,g,p⟩ := h n
  exact ⟨d,g,history d p⟩

theorem allHistory (h : ∀ d, ∀ M : Henkin 3, Terminates M (Code.program d)) :
    Code.EachProof := fun d => history d (h d)

/-- The natural-number comparison must be correct everywhere, not
just on the reachable labels. This is the looser Internal route,
which does not prescribe Code.program d. -/
structure Price (k : Nat) (t : Tree Nat) where
  program : PR 2
  order : Order
  code : List Nat → Nat
  same : ∀ y x, test program y x = if order.lt y x then 1 else 0
  drops : Labels order code t []
  valid : ∀ M : Henkin k, Terminates M program

theorem checkedPrice {k : Nat} {t : Tree Nat} (g : 3 ≤ k) (x : Price k t) :
    ∃ p : Pf, infer (Ctx.empty k) p = some ⟨[],[WO (formula x.program)]⟩ :=
  stock x.program g x.valid

theorem internal (h : ∀ d, Nonempty (Price 3 (Q true d))) : Internal formula := by
  intro d
  obtain ⟨x⟩ := h d
  obtain ⟨p,e⟩ := checkedPrice (Nat.le_refl _) x
  exact ⟨⟨⟨x.program,p,e⟩,x.order,x.same⟩,x.code,x.drops⟩

end Aperture.Names
