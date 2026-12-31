import Mathlib.Computability.RecursiveIn
set_option autoImplicit false

namespace OrdinalAnalysisMathlib.RelativeComputability
open Encodable Primrec Part

variable {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
variable {O : Set (Nat →. Nat)}

theorem comp {f : B→C} {g : A→B} (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (f ∘ g) := by
  unfold ComputableIn RecursiveIn at *
  apply Nat.RecursiveIn.of_eq (Nat.RecursiveIn.comp hf hg)
  intro n
  cases decode (α:=A) n <;> simp [encodek]

theorem pair {f : A→B} {g : A→C} (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => (f a,g a)) := by
  unfold ComputableIn RecursiveIn at *
  apply Nat.RecursiveIn.of_eq (Nat.RecursiveIn.pair hf hg)
  intro n
  cases decode (α:=A) n <;> simp [Seq.seq]

theorem prim_comp {f : B→C} {g : A→B} (hf : Primrec f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => f (g a)) :=
  comp hf.computableIn hg

theorem prim_comp₂ {f : B→C→Nat} {g : A→B} {h : A→C}
    (hf : Primrec₂ f) (hg : ComputableIn O g) (hh : ComputableIn O h) :
    ComputableIn O (fun a => f (g a) (h a)) :=
  comp hf.computableIn₂ (pair hg hh)

theorem nat_code {f : Nat→Nat} (hf : ComputableIn O f) :
    Nat.RecursiveIn O (fun n => Part.some (f n)) :=
  RecursiveIn.iff_nat.mp hf

theorem from_nat_code {f : Nat→Nat} (hf : Nat.RecursiveIn O (fun n => Part.some (f n))) :
    ComputableIn O f := RecursiveIn.iff_nat.mpr hf

/-- Total unbounded search relative to the actual oracle set. The code
tests a numerical predicate and returns the least accepted witness.
Existence is used only for termination, never as a computation oracle. -/
noncomputable def leastWitness (p : Nat→Nat→Bool) (h : ∀ x, ∃ n, p x n=true) (x : Nat) : Nat :=
  Nat.find (h x)

theorem leastWitness_computable {p : Nat→Nat→Bool} (h : ∀ x, ∃ n, p x n=true)
    (hp : ComputableIn₂ O p) : ComputableIn O (leastWitness p h) := by
  classical
  let test : Nat→Nat := fun a => if p a.unpair.1 a.unpair.2 then 0 else 1
  have hp' : ComputableIn O (fun a : Nat => p a.unpair.1 a.unpair.2) :=
    comp hp Primrec.unpair.computableIn
  have testPR : Primrec (fun b : Bool => if b then (0 : Nat) else 1) := by
    exact Primrec.dom_bool _
  have ht : ComputableIn O test := prim_comp testPR hp'
  apply from_nat_code
  apply Nat.RecursiveIn.of_eq (Nat.RecursiveIn.rfind (nat_code ht))
  intro x
  apply (Part.eq_some_iff).mpr
  apply Nat.mem_rfind.mpr
  constructor
  · simp [test,Nat.unpair_pair,leastWitness,Nat.find_spec (h x)]
  · intro m hm
    have notp : p x m ≠ true := Nat.find_min (h x) hm
    simp [test,Nat.unpair_pair,notp]

#print axioms leastWitness_computable
end OrdinalAnalysisMathlib.RelativeComputability
