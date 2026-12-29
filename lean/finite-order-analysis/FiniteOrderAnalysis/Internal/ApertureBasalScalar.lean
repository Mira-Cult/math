import FiniteOrderAnalysis.Internal.ApertureBasalInterface
import FiniteOrderAnalysis.Internal.ApertureDiagramInstructions

/-! Arithmetic at standard parameters in an arbitrary diagram; indexes of pools and history words need not be standard. -/
namespace Aperture.Names.Mixed.Numerics.BasalColours
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical

theorem val_skip (M : Henkin (vmax+2)) (i : NumTm) (n : Nat) :
    val M (Basal.skip n i) = val M i + numeral (model M) n := by
  induction n with
  | zero => simp [Basal.skip]
  | succ n h => rw [Basal.skip,val_s,h,num_s,add_s]

theorem val_skip_zero (M : Henkin (vmax+2)) (n : Nat) :
    val M (Basal.skip n .zero) = numeral (model M) n := by
  rw [val_skip,val_zero,zero_add]

theorem finite_digit (g : Nat) (x : Q B) (p : x < numeral B g) :
    ∃ j : Fin g, x = numeral B j.val := by
  induction g with
  | zero => exact (no_lt_zero _ p).elim
  | succ g ih =>
    rcases small_s p with h|h
    · obtain ⟨j,e⟩ := ih h
      exact ⟨j.castSucc,e⟩
    · exact ⟨Fin.last g,h⟩

theorem colour (g : Nat) (x : Q B) :
    ∃ j : Fin (g+1), two Code.remainder x (numeral B (g+1)) = numeral B j.val :=
  finite_digit _ _ (rem_lt _ _ (by simp))

end
end Aperture.Names.Mixed.Numerics.BasalColours
