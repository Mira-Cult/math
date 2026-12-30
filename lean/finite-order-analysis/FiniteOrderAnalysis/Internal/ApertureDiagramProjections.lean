import FiniteOrderAnalysis.Internal.ApertureDiagramPair

/-! The two literal diagonal scans are jointly inverse to encoding on every model number. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

theorem second_s (x : Q B) :
    second (S x) = if tri (S (second x)) = S x then 0 else S (second x) := by
  rw [second,one,Code.second,evStep,eqIf,evOne,evInc,evInc,evZero,evProj,evProj]
  rfl

theorem first_s (x : Q B) :
    first (S x) = if second (S x) = 0 then S (second x) else one Code.pred (first x) := by
  rw [first,one,Code.first,evStep,choose,evOne,evInc,evInc,evOne,evOne,evProj,evProj]
  rfl

@[simp] theorem second_zero : second (0 : Q B) = 0 := by
  rw [second,one,Code.second,evBase,evZero]

@[simp] theorem first_zero : first (0 : Q B) = 0 := by
  rw [first,one,Code.first,evBase,evZero]

theorem encoded (x : Q B) : encode (first x) (second x) = x := by
  refine inductionQ (P := fun i => encode (first i) (second i) = i) ?_ ?_ ?_ x
  · apply same
    · apply Term.encode
      · apply Term.first; num_expr
      · apply Term.second; num_expr
    · num_expr
  · simp [encode]
  intro i h
  rw [first_s,second_s]
  rcases split (first i) with e|⟨u,e⟩
  · rw [e,encode,zero_add] at h
    rw [tri_s,h,ite_eq_left rfl,ite_eq_left rfl,encode,add_zero,add_zero,tri_s,h]
  · rw [e] at h
    have l : S (second i) ≤ S u + second i := by
      rw [s_add]; exact s_mono (plusLeft _ _)
    have r := le_trans (triMono l) (strip (S u) (second i)).1
    rw [h] at r
    rw [ite_eq_right (lt_ne (lt_s r)),ite_eq_right (S_ne_zero _),e,pred_next,encode,add_s,add_s,
      ←s_add u]
    exact congrArg S h

@[simp] theorem first_pair (x y : Q B) : first (encode x y) = x :=
  (encode_inj (encoded _)).1

@[simp] theorem second_pair (x y : Q B) : second (encode x y) = y :=
  (encode_inj (encoded _)).2

theorem decode_pair (x : Q B) : ∃ i j, x = encode i j :=
  ⟨_,_,(encoded x).symm⟩

end
end Aperture.Names.Mixed.Numerics

