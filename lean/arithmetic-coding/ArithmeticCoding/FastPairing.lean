import ArithmeticCoding.Word

/-! Exact faster implementation of the existing Cantor pairing. The
binary search terminates with the same diagonal as the literal
primitive-recursive pairing; it is an implementation refinement, not a
new coding convention. -/
namespace Aperture.Batch

def triFast (n : Nat) := n*(n+1)/2

theorem twice_tri (n : Nat) : 2*tri n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tri,Nat.mul_add,Nat.add_mul] at ih ⊢
    omega

theorem triFast_eq (n : Nat) : triFast n=tri n := by
  unfold triFast
  rw [←twice_tri]
  omega

def encodeFast (a b : Nat) : Nat := triFast (a+b)+b

theorem encodeFast_eq (a b : Nat) : encodeFast a b=encode a b := by
  simp [encodeFast,encode,triFast_eq]

/-- Binary search with an explicit finite fuel. Starting interval
[0,n+1] admits the numerical bound n; each nonterminal step at least
halves the interval, rather than advancing one Cantor coordinate. -/
def searchDiag (n : Nat) : Nat → Nat → Nat → Nat
  | 0, l, _ => l
  | f+1, l, h =>
    if h≤l+1 then l
    else
      let m := (l+h)/2
      if triFast m ≤ n then searchDiag n f m h else searchDiag n f l m

theorem searchDiag_correct (n f l h : Nat)
    (lo : tri l≤n) (hi : n<tri h) (lh : l<h) (gap : h-l≤f+1) :
    tri (searchDiag n f l h)≤n ∧ n<tri (searchDiag n f l h+1) := by
  induction f generalizing l h with
  | zero =>
    have he : h=l+1 := by omega
    rw [searchDiag,←he]
    exact ⟨lo,hi⟩
  | succ f ih =>
    rw [searchDiag]
    by_cases he : h≤l+1
    · rw [ite_eq_left he]
      have he' : h=l+1 := by omega
      rw [←he']
      exact ⟨lo,hi⟩
    · rw [ite_eq_right he]
      let m := (l+h)/2
      have hml : l<m := by dsimp [m]; omega
      have hmh : m<h := by dsimp [m]; omega
      change tri (if triFast m≤n then searchDiag n f m h else searchDiag n f l m)≤n ∧
        n<tri ((if triFast m≤n then searchDiag n f m h else searchDiag n f l m)+1)
      by_cases hm : triFast m≤n
      · rw [ite_eq_left hm,triFast_eq] at *
        exact ih m h hm hi hmh (by omega)
      · rw [ite_eq_right hm,triFast_eq] at *
        exact ih l m lo (by omega) hml (by omega)

def decodeFast (n : Nat) : Nat × Nat :=
  let k := searchDiag n n 0 (n+1)
  let j := n-triFast k
  (k-j,j)

theorem tri_lower (n : Nat) : n≤tri n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => simp only [tri]; omega

theorem decodeFast_inverse (n : Nat) : encode (decodeFast n).1 (decodeFast n).2=n := by
  let k := searchDiag n n 0 (n+1)
  have h : tri k≤n ∧ n<tri (k+1) := searchDiag_correct n n 0 (n+1) (by simp [tri]) (by have h := tri_lower (n+1); omega) (by omega) (by omega)
  have hj : n-tri k≤k := by rw [tri] at h; omega
  unfold decodeFast encode
  change tri ((k-(n-triFast k))+(n-triFast k))+(n-triFast k)=n
  rw [triFast_eq,Nat.sub_add_cancel hj]
  omega

theorem decodeFast_eq (n : Nat) : decodeFast n=decode n := by
  have h := congrArg decode (decodeFast_inverse n)
  rw [decoded] at h
  exact h


theorem diagonal_halves (lo hi : Nat) (hl : lo+1<hi) :
    let mid := (lo+hi)/2
    mid-lo≤(hi-lo+1)/2 ∧ hi-mid≤(hi-lo+1)/2 := by
  dsimp only
  omega

#print axioms triFast_eq
#print axioms searchDiag_correct
#print axioms decodeFast_eq
end Aperture.Batch

namespace Aperture.KB
open Aperture.Batch

def packFast : Word → Nat
  | [] => 0
  | i::w => encodeFast i (packFast w)+1

theorem packFast_eq (w : Word) : packFast w=pack w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [packFast,pack,ih,encodeFast_eq]

def unpackFast : Nat → Word
  | 0 => []
  | n+1 => (decodeFast n).1 :: unpackFast (decodeFast n).2
termination_by n => n
decreasing_by rw [decodeFast_eq]; exact small _

theorem unpackFast_eq (n : Nat) : unpackFast n=unpack n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [unpackFast,unpack]
    | succ n => rw [unpackFast,unpack,decodeFast_eq,ih _ (small _)]

#print axioms packFast_eq
#print axioms unpackFast_eq
end Aperture.KB
