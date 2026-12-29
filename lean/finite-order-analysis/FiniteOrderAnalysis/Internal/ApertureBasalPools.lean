import FiniteOrderAnalysis.Internal.ApertureBasalRegisterLaws

/-! The pool predicates hold on all declared slots, including zero entries beyond a short encoded word. -/
namespace Aperture.Names.Mixed.Numerics.BasalColours.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical
open Aperture.Names.Mixed.Numerics.Machine

variable {M : Henkin (vmax+2)} {U : NumTm → NumTm → Prop}
  {d : Nat} {l y x : NumTm}

theorem nil_pool : ¬ (ops M U).inPool (data M d).nil y := by
  rintro ⟨i,h,_⟩
  change i<first (val M (raw (nil _))) at h
  rw [val_raw,nil,first_pair] at h
  exact no_lt_zero _ h

theorem cons_pool (h : (ops M U).inPool ((data M d).cons x l) y) :
    Equal M x y ∨ (ops M U).inPool l y := by
  change pool (val M (raw (prepend (val M x) (val M l)))) (val M y) at h
  rw [val_raw,pool,prepend,first_pair,second_pair] at h
  obtain ⟨i,r,e⟩ := h
  rcases split i with rfl|⟨a,rfl⟩
  · rw [item_zero,head_push] at e
    exact Or.inl (val_eq.mp e)
  · rw [item_push] at e
    exact Or.inr ⟨a,s_lt_s.mp r,e⟩

theorem slot (d : Nat) (x : Q B) :
    one (Graded.Code.moveSlot d) x = guarded d (.shift 1) false x := by
  rw [Graded.Code.moveSlot,ap_makeGuard,ap_const,ap_const,ap_const,evProj1]; rfl

theorem moved_pool (h : (ops M U).inPool ((data M d).moved l) y) :
    ∃ x, (ops M U).inPool l x ∧ Equal M ((data M d).guard d (.shift 1) false x) y := by
  change pool (val M (raw (movePool d (val M l)))) (val M y) at h
  rw [val_raw,pool,movePool,first_pair,second_pair] at h
  obtain ⟨i,r,e⟩ := h
  rw [map_item _ _ r,slot] at e
  let x := item (second (val M l)) i
  refine ⟨raw x,⟨i,r,(val_raw _).symm⟩,val_eq.mp ?_⟩
  change val M (raw (guarded _ _ _ (val M (raw x)))) = _
  rw [val_raw,val_raw]; exact e

end
end Aperture.Names.Mixed.Numerics.BasalColours.Machine
