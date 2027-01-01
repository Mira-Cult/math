-- Search terms · clock marker isomorphism | descent | legal histories
import FiniteOrderCollapsing.ClockNativeCuts
import FiniteOrderCollapsing.ClockNativeEmbedding
import OrdinalAnalysis.Capability

/-!
Fixed-grade decorated-history cuts and the actual clock-native marker.
Descent concerns the accepted digit-extension relation. It does not
establish termination of a proof compiler or well-foundedness of
arbitrary recursively supported terms.
-/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.CollapseTransfer
open OrdinalAnalysis FiniteTrace.ClockNative

def cut (g n : Nat) : Capability.Operator.FunctorEmbedding (fixedCutoff g n) (clockOperator g) :=
  fixedToGrade g n

theorem natural (g n : Nat) : Capability.Operator.NaturalFunctorEmbedding (cut g n).component :=
  Capability.Operator.natural_ofFunctorEmbedding (cut g n)

/-- The carrier is raw words, including rejected inputs. -/
def marker (g d : Nat) :
    Capability.Notation.OrderEmbedding (fixedHistoryOrder g d) (fixedMarkerOrder g d) where
  map := mark g d
  legal w hw := ⟨w, hw, rfl⟩
  injective a b _ _ h := by simpa using congrArg readMarker h
  exact a b _ _ := (mark_order_exact g d a b).symm

/-- A node is a legal history of the clock language indexing the collapse.
One move appends one digit, with all accepted continuations allowed. -/
def histories (g : Nat) : RuleFamily Nat (List Nat) where
  root _ := []
  legal := clockLanguage g
  step d := DecoratedHistory.digitStep (clockLanguage g d)

theorem root (g : Nat) : Capability.Reduction.FamilyRootLegal (histories g) := by
  intro d
  apply (clockLanguage_exact g d []).mpr
  cases Aperture.Graded.cap g d true <;> rfl

theorem closed (g : Nat) : Capability.Reduction.FamilyMoveClosed (histories g) :=
  fun _ _ _ _ h => h.1

theorem allStates (g : Nat) : Capability.Reduction.FamilyAllStatesWF (histories g) :=
  fun d => InvImage.wf Subtype.val (clockLanguage_wf g d)

theorem accessible (g d : Nat) :
    Capability.Reduction.RootedAccessibility ((histories g).step d) ((histories g).root d) :=
  ⟨(clockLanguage_wf g d).apply []⟩

def descent (g d : Nat) :
    Capability.Reduction.DescentSpec ((histories g).legal d)
      ((histories g).step d) (fixedMarkerOrder g d) where
  quote := (marker g d).map
  legal := (marker g d).legal
  strict s t hs ht h := by
    apply ((marker g d).exact t s ht hs).mp
    obtain ⟨a, rfl⟩ := h.2
    exact before_extend s a

theorem legal (g d : Nat) :
    Capability.Reduction.DescentLegal ((histories g).legal d)
      (fixedMarkerOrder g d) (mark g d) :=
  (descent g d).legal

theorem strict (g d : Nat) :
    Capability.Reduction.DescentStrict ((histories g).legal d)
      ((histories g).step d) (fixedMarkerOrder g d) (mark g d) :=
  (descent g d).strict

theorem label (g d : Nat) :
    Capability.Reduction.HostDescentLabelExists ((histories g).legal d)
      ((histories g).step d) (fixedMarkerOrder g d) :=
  ⟨descent g d⟩

end OrdinalAnalysisAdapters.CollapseTransfer
