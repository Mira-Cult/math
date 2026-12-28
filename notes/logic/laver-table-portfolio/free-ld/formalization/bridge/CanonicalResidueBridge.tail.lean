namespace LaverTools.FiniteLD

/-- Convert a natural residue to classical rank (label minus one). -/
def residueColumn (n x : Nat) : Rank n := natColumn n (x+n)

/-- The row evaluated in residue coordinates, including residue 0 as top. -/
def residueRow {n : Nat} (op : Rank n → Rank n → Rank n)
    (a : Rank n) (x : Nat) : Nat :=
  (cycle (op a (residueColumn n x))).val

theorem cycle_val_mod {n : Nat} (a : Rank n) :
    (cycle a).val = (a.val+1)%(n+1) := by
  have h : natColumn n (a.val+1)=cycle a := by rw [natColumn_succ, natColumn_val]
  exact (congrArg (fun z : Rank n => z.val) h).symm

theorem cycle_val_zero_iff {n : Nat} (a : Rank n) :
    (cycle a).val=0 ↔ a.val=n := by
  by_cases h : a.val<n
  · simp [cycle, h]
    omega
  · have he : a.val=n := by have := a.isLt; omega
    simp [cycle, first, he]

/-- Shift by one full represented width minus one, then advance one step,
    gives the same residue phase, for every divisor of that width. -/
theorem shifted_phase_succ {n p : Nat} (d : p ∣ n+1) (x : Nat) :
    (((x+n)%p)+1)%p = x%p := by
  rw [← succ_mod_fold, Nat.add_assoc, Nat.add_mod]
  rw [Nat.dvd_iff_mod_eq_zero.mp d, Nat.add_zero, Nat.mod_mod]

theorem shifted_phase_eq {n p : Nat} (d : p ∣ n+1) (x y : Nat) :
    (x+n)%p=(y+n)%p ↔ x%p=y%p := by
  constructor
  · intro h
    have ht := congrArg (fun z : Nat => (z+1)%p) h
    change (((x+n)%p)+1)%p=(((y+n)%p)+1)%p at ht
    rwa [shifted_phase_succ d, shifted_phase_succ d] at ht
  · intro h
    rw [Nat.add_mod x n p, Nat.add_mod y n p, h]

theorem shifted_phase_top {n p : Nat} (hp : 0<p) (d : p ∣ n+1) (x : Nat) :
    (x+n)%p=p-1 ↔ x%p=0 := by
  have hlt := Nat.mod_lt (x+n) hp
  constructor
  · intro h
    rw [← shifted_phase_succ d x, h, show p-1+1=p by omega, Nat.mod_self]
  · intro h
    have hs := shifted_phase_succ d x
    rw [h] at hs
    by_cases he : (x+n)%p+1<p
    · rw [Nat.mod_eq_of_lt he] at hs
      omega
    · omega

theorem ExactRowPeriod.residue_equal {n p : Nat} {op : Rank n → Rank n → Rank n}
    {a : Rank n} (P : ExactRowPeriod op a p) (x y : Nat) :
    residueRow op a x = residueRow op a y ↔ x%p=y%p := by
  unfold residueRow
  have he (u v : Rank n) : (cycle u).val=(cycle v).val ↔ u=v := by
    constructor
    · intro h
      have hf : cycle u=cycle v := Fin.ext h
      have hb := congrArg back hf
      rwa [back_cycle, back_cycle] at hb
    · intro h
      rw [h]
  rw [he]
  unfold residueColumn
  rw [P.equal, shifted_phase_eq P.divides]

theorem ExactRowPeriod.residue_zero {n p : Nat} {op : Rank n → Rank n → Rank n}
    {a : Rank n} (P : ExactRowPeriod op a p) (x : Nat) :
    residueRow op a x=0 ↔ x%p=0 := by
  unfold residueRow residueColumn
  rw [cycle_val_zero_iff, P.phase, shifted_phase_top P.pos P.divides]

namespace Doubling

/-- Lower rank projection of a residue-column encoding agrees with the
    encoding of the same natural residue in the lower table. -/
theorem adjacent_residue_column (n x : Nat) :
    natColumn n (residueColumn (2*(n+1)-1) x).val = residueColumn n x := by
  apply Fin.ext
  change ((x+(2*(n+1)-1))%(2*(n+1)-1+1))%(n+1)=(x+n)%(n+1)
  have hdiv : (n+1) ∣ (2*(n+1)-1+1) := by
    rw [show 2*(n+1)-1+1=2*(n+1) by omega, Nat.mul_comm]
    exact ⟨2,rfl⟩
  rw [Nat.mod_mod_of_dvd _ hdiv]
  rw [Nat.add_mod x (2*(n+1)-1) (n+1), Nat.add_mod x n (n+1)]
  have hshift : (2*(n+1)-1)%(n+1)=n := by
    have h := pred_mod_of_dvd (q:=n+1) (M:=2*(n+1)) (by omega)
      (show n+1 ∣ 2*(n+1) from ⟨2,Nat.mul_comm _ _⟩)
    simpa using h
  rw [hshift, Nat.mod_eq_of_lt (Nat.lt_succ_self _)]

theorem canonical_residue_adjacent (e : Nat) (a : Rank (canonicalRank (e+1)))
    (x : Nat) :
    residueRow (canonical (e+1)) a x % (canonicalRank e+1) =
    residueRow (canonical e) (natColumn (canonicalRank e) a.val) x := by
  let n := canonicalRank e
  have hh := canonical_adjacent e a (residueColumn (canonicalRank (e+1)) x)
  have hcol := adjacent_residue_column n x
  change (canonical (e+1) a (residueColumn (canonicalRank (e+1)) x)).val%(n+1) =
    (canonical e (natColumn n a.val)
      (natColumn n (residueColumn (2*(n+1)-1) x).val)).val at hh
  rw [hcol] at hh
  unfold residueRow
  rw [cycle_val_mod, cycle_val_mod]
  have hd : n+1 ∣ canonicalRank (e+1)+1 := by
    change n+1 ∣ 2*(n+1)-1+1
    rw [show 2*(n+1)-1+1=2*(n+1) by omega, Nat.mul_comm]
    exact ⟨2,rfl⟩
  rw [Nat.mod_mod_of_dvd _ hd, succ_mod_fold, hh]


end Doubling
end LaverTools.FiniteLD
