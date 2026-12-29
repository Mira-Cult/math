import FiniteOrderAnalysis.Internal.ApertureBasalContinuation
import FiniteOrderAnalysis.Internal.ApertureColourLookup

/-! Static link representations, including the full arbitrary-grade pin. Only the link syntax and guard depth are external. -/
namespace Aperture.Names.Mixed.Numerics.BasalColours.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical
open Aperture.Names.Mixed.Numerics.Machine

def bit (B : Base) (b : Bool) := numeral B (Code.bit b)
def key (B : Base) (m : Graded.Link) := numeral B (Graded.Code.link m)

export Aperture.Names.Mixed.Numerics.SharedColours.Machine (bump)

@[simp] theorem bit_false : bit B false=0 := rfl
@[simp] theorem bit_true : bit B true=S 0 := rfl

theorem bit_inj {a b : Bool} (e : bit B a=bit B b) : a=b := by
  cases a <;> cases b <;> simp [Ne.symm (S_ne_zero _)] at e ⊢

theorem neg_bit (b : Bool) : neg (bit B b) = bit B (!b) := by
  cases b <;> simp [neg,ifZero] <;> rfl

theorem shift (B : Base) (n : Nat) :
    key B (.shift n) = encode 0 (encode (numeral B n) 0) := by
  rw [key,Graded.Code.link,num_pair,num_pair]; rfl

theorem lift_key (B : Base) (p : Option Nat) (m : Graded.Link) :
    key B (.lift p m) = bump (numeral B (Code.opt p)) (key B m) := by
  simp only [key,Graded.Code.link,Graded.Code.flags,Graded.Code.base,List.length_cons,num_pair,
    num_pack,num_s,bump,first_pair,second_pair]

theorem lift_exact (B : Base) (p : Option Nat) (m : Graded.Link) :
    liftCode (numeral B (Code.opt p)) (key B m) = key B (.lift p m) := (lift_key B p m).symm

theorem gap_exact (B : Base) (z : Nat) : gapCode (numeral B z) = key B (Graded.gap z) := by
  change loop (Graded.Code.liftCode (Code.constant 0) (.proj 0)) (numeral B z) (key B (.shift 1)) = _
  induction z with
  | zero => rw [Graded.gap,num_zero,loop_zero]
  | succ z h =>
    rw [Graded.gap,num_s,loop_s,h,ap_liftCode,ap_const,evProj1]
    exact lift_exact B none _

theorem shift_exact (B : Base) (n : Nat) :
    shiftLink (numeral B n) = key B (.shift n) := (shift B n).symm

theorem pin_exact (B : Base) (c : Basal.Hue vmax) (n : Nat) :
    pin (numeral B c.val) (numeral B n) = key B (Basal.hitLink c n) := by
  cases c using Fin.cases with
  | zero =>
    rw [pin,ifZero,ite_eq_left (show numeral B (0 : Basal.Hue vmax).val = 0 from rfl)]
    exact shift_exact _ _
  | succ j =>
    have nzero : numeral B j.succ.val ≠ 0 := S_ne_zero _
    rw [pin,ifZero,ite_eq_right nzero,num_pred,shift_exact]
    exact lift_exact B (some j.val) _

end
end Aperture.Names.Mixed.Numerics.BasalColours.Machine
