import FiniteOrderCollapsingArithmetic.ClockNativeIsomorphism
import FiniteOrderCollapsing.ClockNativeEmbedding

/-! The fixed-width history embedding into the original all-input
raw collapse syntax. The codomain is the full raw legal term order;
this lower comparison is not a well-foundedness claim for that order. -/
set_option autoImplicit false
namespace FiniteTrace.ClockNative.Parity
open OrdinalAnalysis StagedBH

theorem zeroStage_mark (g d : Nat) (w : List Nat) : zeroStage (mark g d w) := by
  simp [mark,zeroStage,omegaSupports]

def fixedHostMark (g d : Nat) (a : (fixedHistoryOrder g d).Carrier) : hostOrder.Carrier :=
  ⟨mark g d a.val,zeroStage_mark g d a.val,
    ⟨g+d,mark_legal g d (g+d) a.val (Nat.le_refl _) a.property⟩⟩

def fixedHostEmbedding (g d : Nat) :
    StrictEmbedding (fixedHistoryOrder g d).lt hostOrder.lt where
  embed := fixedHostMark g d
  injective := by
    intro a b h
    apply Subtype.ext
    have h' := congrArg (fun t : hostOrder.Carrier => readMarker t.val) h
    simpa [fixedHostMark] using h'
  exact := fun a b => mark_order_exact g d a.val b.val

noncomputable def fixedRawEmbedding (g d : Nat) :
    StrictEmbedding (fixedHistoryOrder g d).lt numericOrder.lt where
  embed a := clockNativeOrderIso.forward.embed (fixedHostMark g d a)
  injective _ _ h := (fixedHostEmbedding g d).injective _ _
    (clockNativeOrderIso.forward.injective _ _ h)
  exact a b := (clockNativeOrderIso.forward.exact _ _).trans
    ((fixedHostEmbedding g d).exact a b)

#print axioms fixedHostEmbedding
#print axioms fixedRawEmbedding
end FiniteTrace.ClockNative.Parity
