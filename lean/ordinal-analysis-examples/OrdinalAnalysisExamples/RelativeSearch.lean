import Mathlib.Computability.RecursiveIn
import Mathlib.Computability.PartrecCode
import OrdinalAnalysisExamples.Selection
import ArithmeticCodingMathlib.PrimrecBridge

/-! Relative computation layer: the supplied oracle is a set of partial
natural-number functions, with no restriction on its strength. All
computability witnesses are Mathlib's actual recursive-in relation. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.RelativeSearch
open Nat.Partrec Nat.Partrec.Code

abbrev Oracle := Set (Nat →. Nat)
def TotalIn (O : Oracle) (f : Nat → Nat) : Prop :=
  Nat.RecursiveIn O (fun n => Part.some (f n))

variable {O : Oracle}
theorem prim {f : Nat → Nat} (h : Primrec f) : TotalIn O f :=
  (Nat.Partrec.of_primrec (Primrec.nat_iff.mp h)).recursiveIn

theorem comp {f g : Nat → Nat} (hf : TotalIn O f) (hg : TotalIn O g) :
    TotalIn O (fun n => f (g n)) := by
  apply Nat.RecursiveIn.of_eq (.comp hf hg)
  intro n
  simp

theorem pair {f g : Nat → Nat} (hf : TotalIn O f) (hg : TotalIn O g) :
    TotalIn O (fun n => Nat.pair (f n) (g n)) := by
  apply Nat.RecursiveIn.of_eq (.pair hf hg)
  intro n
  apply Part.ext
  simp [Seq.seq,Part.bind,Part.assert,Part.mem_some_iff,eq_comm]

theorem binary {f g : Nat → Nat} {b : Nat → Nat → Nat}
    (hb : Primrec₂ b) (hf : TotalIn O f) (hg : TotalIn O g) :
    TotalIn O (fun n => b (f n) (g n)) := by
  have dec : Primrec (fun n => b (Nat.unpair n).1 (Nat.unpair n).2) :=
    hb.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  have q := comp (prim dec) (pair hf hg)
  apply Nat.RecursiveIn.of_eq q
  intro n
  simp

/-- Relative primitive recursion for a numerical prefix sum. -/
theorem prefixSum {f : Nat → Nat} (hf : TotalIn O f) :
    TotalIn O (fun n => n.rec 0 (fun i a => a + f i)) := by
  have base := prim (O:=O) (Primrec.const (α:=Nat) (0:Nat))
  let i := fun k : Nat => (Nat.unpair (Nat.unpair k).2).1
  let a := fun k : Nat => (Nat.unpair (Nat.unpair k).2).2
  have iPR : Primrec i := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have aPR : Primrec a := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have step := binary Primrec.nat_add (prim (O:=O) aPR) (comp hf (prim iPR))
  have r := Nat.RecursiveIn.prec base step
  have pairPR : Primrec (fun n : Nat => Nat.pair 0 n) :=
    Primrec₂.natPair.comp (Primrec.const 0) Primrec.id
  apply Nat.RecursiveIn.of_eq (.comp r (prim (O:=O) pairPR))
  intro n
  change (Part.some (Nat.pair 0 n)).bind (fun p =>
    (Nat.unpair p).2.rec (Part.some 0) (fun k ih => ih.bind (fun j =>
      Part.some (a (Nat.pair (Nat.unpair p).1 (Nat.pair k j)) + f (i (Nat.pair (Nat.unpair p).1 (Nat.pair k j))))))) = _
  rw [Part.bind_some,Nat.unpair_pair]
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Nat.rec (motive := fun _ => Part Nat) (Part.some 0) (fun k ih =>
      ih.bind (fun j => Part.some (a (Nat.pair 0 (Nat.pair k j)) + f (i (Nat.pair 0 (Nat.pair k j)))))) n).bind
        (fun j => Part.some (a (Nat.pair 0 (Nat.pair n j)) + f (i (Nat.pair 0 (Nat.pair n j))))) = _
    rw [ih,Part.bind_some]
    simp [a,i]

/-- Actual total minimization, not a proof choice used as a program. -/
theorem leastRelative {p : Nat → Nat → Nat}
    (hp : TotalIn O (fun n => p (Nat.unpair n).1 (Nat.unpair n).2))
    (existsZero : ∀ a, ∃ n, p a n = 0) :
    ∃ f : Nat → Nat, TotalIn O f ∧ (∀ a, p a (f a) = 0) ∧
      ∀ a n, p a n = 0 → f a ≤ n := by
  classical
  let f := fun a => Nat.find (existsZero a)
  refine ⟨f, ?_, fun a => Nat.find_spec (existsZero a), fun a n h => Nat.find_min' (existsZero a) h⟩
  have h := Nat.RecursiveIn.rfind hp
  apply Nat.RecursiveIn.of_eq_tot h
  intro a
  change f a ∈ Nat.rfind (fun n : Nat => Part.map (fun m : Nat => decide (m = 0)) (Part.some (p (Nat.unpair (Nat.pair a n)).1 (Nat.unpair (Nat.pair a n)).2)))
  simp only [Nat.unpair_pair,Part.map_some]
  apply Nat.mem_rfind.mpr
  simp only [Part.mem_some_iff,eq_comm (a := true),eq_comm (a := false),decide_eq_true_eq,decide_eq_false_iff_not]
  exact ⟨Nat.find_spec (existsZero a), fun hn => Nat.find_min (existsZero a) hn⟩

theorem least {p : Nat → Nat → Nat} (hp : Primrec₂ p)
    (existsZero : ∀ a, ∃ n, p a n = 0) :
    ∃ f : Nat → Nat, TotalIn O f ∧ (∀ a, p a (f a) = 0) ∧
      ∀ a n, p a n = 0 → f a ≤ n :=
  leastRelative (prim (hp.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.snd.comp Primrec.unpair))) existsZero

#print axioms prefixSum
#print axioms least
#print axioms leastRelative
end OrdinalProperties.RelativeSearch
