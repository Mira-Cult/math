import Mathlib.Computability.Primrec.List
import ArithmeticCoding.Primitive

/-! Soundness of the literal primitive recursive calculus against
Mathlib's independent definition of primitive recursiveness. -/
namespace Aperture.ComputabilityBridge
open Bridge List.Vector
theorem evalPrim {n : Nat} (p : PR n) :
    @Nat.Primrec' n (fun v => p.eval (fun i=>v.get i)) := by
  induction p with
  | zero => exact Nat.Primrec'.const 0
  | succ => exact Nat.Primrec'.succ.of_eq (fun v=>by simp [PR.eval,List.Vector.get_zero])
  | proj i => exact Nat.Primrec'.get i
  | comp f gs hf hg =>
    apply (hf.comp _ hg).of_eq
    intro v
    simp [PR.eval,List.Vector.get_ofFn]
  | recN b f hb hf =>
    let S : List.Vector Nat (_+2) → Nat := fun v =>
      f.eval (fun i => Fin.cases (v.get 1) (fun j=>Fin.cases (v.get 0) (fun k=>v.get k.succ.succ) j) i)
    have hs : Nat.Primrec' S :=
      (hf.comp (fun i => Fin.cases (fun v=>v.get 1) (fun j=>Fin.cases (fun v=>v.get 0)
        (fun k v=>v.get k.succ.succ) j) i) (fun i=>Fin.cases (Nat.Primrec'.get 1)
        (fun j=>Fin.cases (Nat.Primrec'.get 0) (fun k=>Nat.Primrec'.get k.succ.succ) j) i)).of_eq
          (fun v=>by
            simp only [S,List.Vector.get_ofFn]
            congr 1
            funext i
            refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>?_) j) i <;> rfl)
    apply (Nat.Primrec'.prec hb hs).of_eq
    intro v
    simp only [PR.eval,List.Vector.get_zero]
    have e (i : Fin _) : v.tail.get i=v.get i.succ := by simp
    simp only [e]
    generalize v.head = h
    induction h with
    | zero => rfl
    | succ h ih =>
      simp only [ih,S]
      congr 1
      funext i
      refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>?_) j) i
      · simp only [Fin.cases_zero,Bridge.cons]; rw [show (1:Fin (_+2))=(0:Fin (_+1)).succ from rfl,get_cons_succ,get_cons_zero]
      · simp only [Fin.cases_succ,Fin.cases_zero,Bridge.cons,get_cons_zero]
      · simp only [Fin.cases_succ,Bridge.cons,get_cons_succ,e]
theorem unaryPrim (p : PR 1) : Primrec (fun n=>p.eval (fun _=>n)) := by
  apply Nat.Primrec'.prim_iff₁.mp
  apply (evalPrim p).of_eq
  intro v
  congr 1
  funext i
  exact Fin.cases (by simp [List.Vector.get_zero]) (fun j=>j.elim0) i
theorem binaryPrim (p : PR 2) : Primrec₂ (test p) := by
  apply Nat.Primrec'.prim_iff₂.mp
  apply (evalPrim p).of_eq
  intro v
  unfold test
  congr 1
  funext i
  refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>k.elim0) j) i
  · simp [Bridge.cons,List.Vector.get_zero]
  · simp only [←List.Vector.get_zero,List.Vector.get_tail]
    rfl
#print axioms evalPrim
#print axioms unaryPrim
#print axioms binaryPrim
end Aperture.ComputabilityBridge
