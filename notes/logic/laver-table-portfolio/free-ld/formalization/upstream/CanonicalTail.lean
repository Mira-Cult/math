namespace LaverTools.FiniteLD.Doubling

def canonicalRank : Nat → Nat
  | 0 => 0
  | e+1 => 2*(canonicalRank e+1)-1

def canonical : (e : Nat) → Rank (canonicalRank e) → Rank (canonicalRank e) → Rank (canonicalRank e)
  | 0 => fun a _ => a
  | e+1 => doubleOp (canonicalRank e+1)

theorem canonical_size (e : Nat) : canonicalRank e+1=2^e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change 2*(canonicalRank e+1)-1+1=2^(e+1)
    rw [show 2*(canonicalRank e+1)-1+1=2*(canonicalRank e+1) by omega,
      ih,Nat.pow_succ,Nat.mul_comm]

theorem canonical_laws (e : Nat) : Laws (canonical e) := by
  induction e with
  | zero =>
    constructor
    · intro a
      apply Fin.ext
      have h := a.isLt
      have a0 : a.val=0 := by change a.val<1 at h; omega
      have z : cycle a = first 0 := by
        simp only [cycle, canonicalRank, a0, Nat.lt_irrefl, dite_false]
      rw [z]
      exact a0
    · intros
      rfl
  | succ e ih => exact doubling ih

theorem canonical_adjacent (e : Nat) (a b : Rank (canonicalRank (e+1))) :
    (canonical (e+1) a b).val%(canonicalRank e+1) =
      (canonical e (natColumn (canonicalRank e) a.val)
        (natColumn (canonicalRank e) b.val)).val :=
  double_projection (canonical_laws e) a b

#print axioms canonical_laws
#print axioms canonical_adjacent
end LaverTools.FiniteLD.Doubling

