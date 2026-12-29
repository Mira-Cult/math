import FiniteOrderAnalysis.Internal.ApertureBasalChecker
import FiniteOrderAnalysis.Internal.ApertureBasalBoardProof
import FiniteOrderAnalysis.Internal.ApertureDiagramCodeLink

/-! The order seen by the diagram's actual arithmetic formula is the quotient checker. -/
namespace Aperture.Names.Mixed.Numerics.BasalColours
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical

def model (M : Henkin (vmax+2)) : Base := ⟨vmax+2,by omega,M⟩
abbrev val (M : Henkin (vmax+2)) := lit (model M)
variable {M : Henkin (vmax+2)}

theorem val_eq {x y : NumTm} : val M x=val M y ↔ Equal M x y := lit_eq
@[simp] theorem val_raw (x : Q (model M)) : val M (raw x)=x := lit_raw _
@[simp] theorem val_zero (M : Henkin (vmax+2)) : val M .zero = 0 := rfl
@[simp] theorem val_s (x : NumTm) : val M x.succ = S (val M x) := lit_next _ _

theorem val_lt {x y : NumTm} : Basal.Lt M x y ↔ val M x < val M y := by
  constructor
  · rintro ⟨t,e⟩
    have h := (lit_eq (B := model M)).mpr e
    rw [lit_next,lit_add] at h
    exact ⟨val M t,(s_add _ _).trans h.symm⟩
  · rintro ⟨t,e⟩
    refine ⟨raw t,(lit_eq (B := model M)).mp ?_⟩
    rw [lit_next,lit_add,lit_raw,←s_add]; exact e.symm

theorem earlier_iff (F : Nat) (d : Nat) (y x : NumTm) :
    Basal.Earlier M (Graded.Code.program F d) y x ↔ less F d (val M y) (val M x) :=
  relation_iff (model M) _ _ _

end
end Aperture.Names.Mixed.Numerics.BasalColours
