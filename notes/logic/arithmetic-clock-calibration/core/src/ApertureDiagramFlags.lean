import ApertureDiagramContinuation

/-! Static link representations, including lifted and wrong-pinned flags. Only the link syntax and guard depth are external. -/
namespace Aperture.Names.Mixed.Numerics.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

def bit (B : Base) (b : Bool) := numeral B (Code.bit b)
def key (B : Base) (m : Link) := numeral B (Code.link m)

def bump (p m : Q B) :=
  encode (S (first m)) (encode (first (second m)) (push p (second (second m))))

@[simp] theorem bit_false : bit B false=0 := rfl
@[simp] theorem bit_true : bit B true=S 0 := rfl

theorem bit_inj {a b : Bool} (e : bit B a=bit B b) : a=b := by
  cases a <;> cases b <;> simp [Ne.symm (S_ne_zero _)] at e ⊢

theorem neg_bit (b : Bool) : neg (bit B b) = bit B (!b) := by
  cases b <;> simp [neg,ifZero] <;> rfl

theorem shift (B : Base) (n : Nat) :
    key B (.shift n) = encode 0 (encode (numeral B n) 0) := by
  rw [key,Code.link,num_pair,num_pair]; rfl

theorem lift_key (B : Base) (p : Bool) (m : Link) :
    key B (.lift p m) = bump (bit B p) (key B m) := by
  simp only [key,Code.link,Code.flags,Code.base,List.length_cons,num_pair,
    num_pack,num_s,bump,first_pair,second_pair,bit]

theorem wrong_key (B : Base) (m : Link) :
    key B (.wrongPin m) = bump (numeral B 2) (key B m) := by
  simp only [key,Code.link,Code.flags,Code.base,List.length_cons,num_pair,
    num_pack,num_s,bump,first_pair,second_pair]

theorem lift_exact (B : Base) (p : Bool) (m : Link) :
    liftCode p (key B m) = key B (.lift p m) := (lift_key B p m).symm

theorem gap_exact (B : Base) (z : Nat) : gapCode (numeral B z) = key B (gap z) := by
  change loop (Code.liftCode false (.proj 0)) (numeral B z) (key B (.shift 1)) = _
  induction z with
  | zero => rw [gap,num_zero,loop_zero]
  | succ z h => rw [gap,num_s,loop_s,h,ap_liftCode,evProj1,lift_exact]

theorem shift_exact (B : Base) (n : Nat) :
    shiftLink (numeral B n) = key B (.shift n) := (shift B n).symm

theorem pin_exact (B : Base) (c : Bool) (n : Nat) :
    pin c (numeral B n)=key B (hitLink c n) := by
  cases c
  · exact shift_exact _ _
  · change liftCode true (shiftLink (one Code.pred (numeral B n))) = _
    rw [num_pred,shift_exact,lift_exact]; rfl

end
end Aperture.Names.Mixed.Numerics.Machine
