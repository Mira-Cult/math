import GradedClocks.Realization.CPS.Trace

namespace Aperture.Pure.LazyCPS
set_option autoImplicit false

inductive BValue where
  | free (i : Nat)
  | clos (b : S) (ρ : Nat → BValue)
  | poly (b : S) (ρ : Nat → BValue)
  | num (n : Nat)
  | numBody (n : Nat)
  | iter (n : Nat) (f : BValue)

def bExtend (v : BValue) (ρ : Nat → BValue) : Nat → BValue
  | 0 => v
  | i+1 => ρ i

mutual
inductive BEval (g : Nat → Nat) : S → (Nat → BValue) → Nat → BValue → Nat → Prop where
  | var (i ρ q) : BEval g (.var i) ρ q (ρ i) q
  | lam (b ρ q) : BEval g (.lam b) ρ q (.clos b ρ) q
  | gen (b ρ q) : BEval g (.gen b) ρ q (.poly b ρ) q
  | draw (ρ q) : BEval g .draw ρ q (.num (g q)) (q+1)
  | app {f a ρ q r s z u v w} : BEval g f ρ q u r → BEval g a ρ r v s →
      BApply g u v s w z → BEval g (.app f a) ρ q w z
  | spec {b ρ q r s u v} : BEval g b ρ q u r → BOpen g u r v s →
      BEval g (.spec b) ρ q v s
inductive BApply (g : Nat → Nat) : BValue → BValue → Nat → BValue → Nat → Prop where
  | beta {b ρ a q v r} : BEval g b (bExtend a ρ) q v r → BApply g (.clos b ρ) a q v r
  | numBody (n f q) : BApply g (.numBody n) f q (.iter n f) q
  | iter {n f x q v r} : BIterate g f n x q v r → BApply g (.iter n f) x q v r
inductive BOpen (g : Nat → Nat) : BValue → Nat → BValue → Nat → Prop where
  | poly {b ρ q v r} : BEval g b ρ q v r → BOpen g (.poly b ρ) q v r
  | num (n q) : BOpen g (.num n) q (.numBody n) q
inductive BIterate (g : Nat → Nat) : BValue → Nat → BValue → Nat → BValue → Nat → Prop where
  | zero (f x q) : BIterate g f 0 x q x q
  | succ {f n x y v q r s} : BApply g f x q y r → BIterate g f n y r v s →
      BIterate g f (n+1) x q v s
end

end Aperture.Pure.LazyCPS
