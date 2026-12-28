import GradedClocks.Internal.ApertureTierEmit

/-! Static scan for the finite-grade hereditary adapter. No raw code, clock or
numerical answers occur in the bound. It records source requests, not a proof
that the erased program delivers at a given width. -/
namespace Aperture.Tier.Scan
open Aperture.Pure

def ht : Ty → Nat
  | .var _ | .ground => 0
  | .arr u v => max (ht u) (ht v) + 1
  | .all _ u => ht u + 1
  | .app _ _ u => ht u + 5

@[simp] theorem ht_rename (r : Rename) (u : Ty) : ht (rename r u) = ht u := by
  induction u generalizing r <;> simp_all [rename,ht]

@[simp] theorem ht_operand (j k : Nat) (a : Ty) : ht (operand j k a) = ht a :=
  ht_rename _ _

@[simp] theorem ht_argOperand (j : Nat) (a : Ty) (k : Nat) :
    ht (argOperand j a k) = ht a := by
  cases k <;> simp [argOperand]

/-- Current obligation, including the normalized result. -/
def cost (j c : Nat) (a u : Ty) := max (ht a) (max (ht u) (ht (inst j c a u)))

/-- Follow every same-grade request. At an active head also follow the
lower-grade request at the actual normalized operand, including under its binder. -/
def walk (j : Nat) (down : Ty → Ty → Nat) : Nat → Ty → Ty → Nat
  | c, a, .ground => cost j c a .ground
  | c, a, .var i => cost j c a (.var i)
  | c, a, .arr u v => max (cost j c a (.arr u v))
      (max (walk j down c a u) (walk j down c a v))
  | c, a, .all k u => max (cost j c a (.all k u))
      (walk j down (raised j c k) (operand j k a) u)
  | c, a, .app k f u =>
      let z := localCut j c k
      let b := argOperand j a k
      max (cost j c a (.app k f u))
        (max (walk j down z b u)
          (if j = k+1 ∧ c = f then down (inst j z b u) a else 0))

def scan : Nat → Nat → Ty → Ty → Nat
  | 0 => walk 0 (fun _ _ => 0)
  | k+1 => walk (k+1) (scan k 0)

def Req (H j c : Nat) (a u : Ty) : Prop := scan j c a u ≤ H

variable {H j c k f : Nat} {a u v : Ty}

theorem Req.bounds (p : Req H j c a u) :
    ht a ≤ H ∧ ht u ≤ H ∧ ht (inst j c a u) ≤ H := by
  have b : cost j c a u ≤ H := by
    cases j <;> cases u <;> simp only [Req,scan,walk,Nat.max_le] at p <;>
      first | exact p | exact p.1
  exact ⟨(Nat.max_le.mp b).1,Nat.max_le.mp (Nat.max_le.mp b).2⟩

theorem Req.arr (p : Req H j c a (.arr u v)) : Req H j c a u ∧ Req H j c a v := by
  cases j <;> simp only [Req,scan,walk,Nat.max_le] at p ⊢ <;> exact p.2

theorem Req.all (p : Req H j c a (.all k u)) :
    Req H j (raised j c k) (operand j k a) u := by
  cases j <;> simp only [Req,scan,walk,Nat.max_le] at p ⊢ <;> exact p.2

theorem Req.app (p : Req H j c a (.app k f u)) :
    Req H j (localCut j c k) (argOperand j a k) u := by
  cases j <;> simp only [Req,scan,walk,Nat.max_le] at p ⊢ <;> exact p.2.1

theorem Req.active (p : Req H (k+1) c a (.app k c u)) :
    Req H k 0 (inst (k+1) (localCut (k+1) c k) (argOperand (k+1) a k) u) a := by
  simp only [Req,scan,walk,Nat.max_le, true_and,ite_true] at p
  exact p.2.2

/-- Include every derivation result, with an entire request tree at each
specialization. Free context bounds can instead be passed at the root. -/
def height {Γ m a} : Deriv Γ m a → Nat
  | .var (a := t) _ => ht t
  | .lam (a := t) (u := b) d => max (ht (.arr t b)) (height d)
  | .app (b := t) d e => max (ht t) (max (height d) (height e))
  | .z => 0
  | .q d => height d
  | .gen (j := l) (a := t) d => max (ht (.all l t)) (height d)
  | .spec (j := l) (a := t) x d => max (scan l 0 x t) (height d)

variable {Γ : List Ty} {m : T} {x : Ty}

theorem spec {D : Deriv Γ m (.all j a)}
    (h : height (Deriv.spec (j := j) x D) ≤ H) : Req H j 0 x a := by
  rw [height] at h
  exact (Nat.max_le.mp h).1

theorem resultLe (D : Deriv Γ m a) : ht a ≤ height D := by
  cases D with
  | var => exact Nat.le_refl _
  | lam | gen | app => rw [height]; exact Nat.le_max_left _ _
  | z | q => exact Nat.zero_le _
  | spec x d => exact (spec (D := d) (x := x) (Nat.le_refl _)).bounds.2.2

/-- Concrete control for the scan only, not the least clean width. -/
theorem captureHeight : height Capture4.typing = 15 := rfl

end Aperture.Tier.Scan
