import FiniteOrderAnalysis.Internal.ApertureDiagramInterface

/-! Arithmetic at standard parameters in an arbitrary diagram; indexes of pools and history words need not be standard. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

@[simp] theorem num_zero : numeral B 0 = 0 := rfl
theorem num_s (n : Nat) : numeral B (n+1)=S (numeral B n) := rfl

@[simp] theorem num_eq {i j : Nat} : numeral B i = numeral B j ↔ i=j := by
  induction i generalizing j with
  | zero =>
    cases j <;> simp [numeral,Ne.symm (S_ne_zero _)]
  | succ i h =>
    cases j with
    | zero => simp [numeral]
    | succ j => rw [num_s,num_s,S_inj,h,Nat.succ.injEq]

@[simp] theorem num_eq_zero {i : Nat} : numeral B i = 0 ↔ i=0 :=
  num_eq (j := 0)
@[simp] theorem zero_eq_num {i : Nat} : 0 = numeral B i ↔ 0=i :=
  num_eq (i := 0)

theorem num_add (B : Base) (i j : Nat) :
    numeral B (i+j)=numeral B i+numeral B j := by
  induction j with
  | zero => simp
  | succ j h => rw [Nat.add_succ,num_s,num_s j,add_s,h]

theorem num_tri (B : Base) (i : Nat) : numeral B (Batch.tri i)=tri (numeral B i) := by
  induction i with
  | zero => simp [Batch.tri]
  | succ i h => rw [Batch.tri,num_s,num_add,h,num_s i,tri_s]

theorem num_pair (B : Base) (i j : Nat) :
    numeral B (Batch.encode i j)=encode (numeral B i) (numeral B j) := by
  rw [Batch.encode,num_add,num_tri,num_add,encode]

theorem num_pack (B : Base) (i : Nat) (w : KB.Word) :
    numeral B (KB.pack (i::w)) = push (numeral B i) (numeral B (KB.pack w)) := by
  rw [KB.pack,num_s,num_pair]; rfl

theorem num_pred (B : Base) (i : Nat) :
    one Code.pred (numeral B i)=numeral B (i-1) := by
  cases i with
  | zero => simp
  | succ i => rw [num_s,pred_next]; rfl

theorem val_skip (M : Henkin 3) (i : NumTm) (n : Nat) :
    val M (Board.skip n i) = val M i + numeral (model M) n := by
  induction n with
  | zero => simp [Board.skip]
  | succ n h => rw [Board.skip,val_s,h,num_s,add_s]

theorem val_skip_zero (M : Henkin 3) (n : Nat) :
    val M (Board.skip n .zero) = numeral (model M) n := by
  rw [val_skip,val_zero,zero_add]

theorem small_s {x : Q B} {j : Nat} (h : x < numeral B (j+1)) :
    x < numeral B j ∨ x=numeral B j := by
  by_cases e : x=numeral B j
  · exact Or.inr e
  · exact Or.inl (lt_of_le (le_of_lt_s h) e)

end
end Aperture.Names.Mixed.Numerics
