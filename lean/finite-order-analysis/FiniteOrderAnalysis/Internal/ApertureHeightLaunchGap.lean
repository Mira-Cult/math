import FiniteOrderAnalysis.Internal.ApertureHeightUnion
import FiniteOrderAnalysis.Internal.ApertureGradedFlatten
import FiniteOrderAnalysis.Internal.ApertureGradedLift

/-! A separate endpoint: the two-launch game comes within one step
of the desired union. No assumption of strict growth between theories
occurs in the bounds. The last equivalence isolates that question. -/
namespace Aperture.Levels
open Tree Tier.Source
open Graded.Flatten (ProperWidths widthNode forward oneBound criterion finalCase)

theorem properWidths (full : Bool) : ProperWidths full := by
  intro r d rev
  have k : 3 ≤ r+3 := Nat.le_add_left _ _
  exact properCap k d full (Tree.trans rev (Graded.fullBound _ _ _))

theorem launchWidth (r : Nat) (full : Bool) :
    Same (Tree.node fun d => Graded.cap (r+1) d full) (level (r+3) full) :=
  widthNode full (properWidths full) r

theorem gap (full : Bool) :
    horizon full ≼ Graded.capOmega full ∧
    Graded.capOmega full ≼ Tree.node (fun _ => horizon full) :=
  ⟨forward full,oneBound full (properWidths full)⟩

def Escape (full : Bool) :=
  ∀ r, ∃ s, Earlier (level (r+3) full) (level (s+3) full)

theorem noLast (full : Bool) :
    Same (horizon full) (Graded.capOmega full) ↔ Escape full := criterion full

theorem terminalLevel (full : Bool) (h : ¬Escape full) :
    Same (Graded.capOmega full) (Tree.node fun _ => horizon full) :=
  finalCase full (properWidths full) h

/-- Embedding of the proof-side order into actual physical history
codes of the *computed* width. It does not assert equality of these
two individual order types. -/
theorem embed {k} (kg : 3 ≤ k) (i : Present k) :
    let m := i.toInput
    ∃ f, Graded.Raw.Lifted (Target.program m) (Target.fits m) (order i) (k-2) f ∧
      ∀ y x, Bridge.test (Graded.Code.program (k-2) (Target.budget m).2)
        (KB.pack (f y)) (KB.pack (f x)) = Bridge.test i.code y x :=
  Target.direct i.toInput (order i) kg (represents i)

end Aperture.Levels
