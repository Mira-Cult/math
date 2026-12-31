import Mathlib.Computability.Primrec.List
import ArithmeticCoding.Primitive

/-! Optional Mathlib bridge: every n-ary primitive-recursive function
in Mathlib's independent standard definition has a literal code in
the public arithmetic-coding PR syntax. No Mathlib dependency is
introduced into the numerical core. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.ComputabilityBridge
open Bridge List.Vector

def swapStep {n : Nat} (r : PR (n+2)) : PR (n+2) :=
  .comp r (Fin.cases (.proj 1)
    (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))

theorem evalSwap {n : Nat} (r : PR (n+2)) (i a : Nat) (v : Fin n → Nat) :
    (swapStep r).eval (Bridge.cons a (Bridge.cons i v)) = r.eval (Bridge.cons i (Bridge.cons a v)) := by
  unfold swapStep
  rw [PR.eval]
  congr 1
  funext j
  refine Fin.cases ?_ (fun t => Fin.cases ?_ (fun k => ?_) t) j <;> rfl

theorem vectorCons {n : Nat} (x : Nat) (v : Fin n → Nat) :
    ofFn (Bridge.cons x v) = x ::ᵥ ofFn v := by
  apply List.Vector.ext
  intro i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Bridge.cons]

theorem literalPR {n : Nat} {f : List.Vector Nat n → Nat}
    (h : Nat.Primrec' f) : ∃ p : PR n, ∀ v, p.eval v = f (ofFn v) := by
  induction h with
  | zero => exact ⟨.zero,fun _ => rfl⟩
  | succ => exact ⟨.succ,fun _ => by simp [PR.eval,head_ofFn]⟩
  | get i => exact ⟨.proj i,fun _ => by simp [PR.eval]⟩
  | comp g _ _ ihf ihg =>
    obtain ⟨p,hp⟩ := ihf
    let q i := Classical.choose (ihg i)
    have valQ i := Classical.choose_spec (ihg i)
    refine ⟨.comp p q,?_⟩
    intro v
    rw [PR.eval,hp]
    congr 1
    congr 1
    funext i
    exact valQ i v
  | @prec n f g _ _ ihf ihg =>
    obtain ⟨base,hbase⟩ := ihf
    obtain ⟨step,hstep⟩ := ihg
    refine ⟨.recN base (swapStep step),?_⟩
    intro v
    simp only [PR.eval,head_ofFn,tail_ofFn]
    let rest := fun i : Fin n => v i.succ
    change Nat.rec (motive := fun _ => Nat) (base.eval rest)
      (fun i a => (swapStep step).eval (Bridge.cons a (Bridge.cons i rest))) (v 0) =
        Nat.rec (motive := fun _ => Nat) (f (ofFn rest)) (fun i a => g (i ::ᵥ a ::ᵥ ofFn rest)) (v 0)
    generalize v 0 = m
    induction m with
    | zero => exact hbase _
    | succ m ih =>
      dsimp only
      rw [evalSwap,hstep,vectorCons,vectorCons,ih]

theorem literalPR₂ {f : Nat → Nat → Nat} (h : Primrec₂ f) :
    ∃ p : PR 2, ∀ a b, Bridge.test p a b = f a b := by
  have hh := (Nat.Primrec'.prim_iff₂).mpr h
  obtain ⟨p,hp⟩ := literalPR hh
  refine ⟨p,?_⟩
  intro a b
  exact hp (Bridge.cons a (Bridge.cons b Fin.elim0))

#print axioms literalPR
#print axioms literalPR₂
end Aperture.ComputabilityBridge
