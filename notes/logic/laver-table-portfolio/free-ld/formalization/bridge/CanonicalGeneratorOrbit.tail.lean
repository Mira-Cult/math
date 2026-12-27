namespace LaverTools.FiniteLD.Doubling

/-- Actual monogenic generator with residue 1 at every level. -/
def canonicalGenerator : CoherentRows where
  a := fun e => residueColumn (canonicalRank e) 1
  adjacent := fun e => adjacent_residue_column (canonicalRank e) 1

theorem canonicalGenerator_value (e : Nat) :
    canonicalGenerator.value e=1%2^e := by
  change (cycle (residueColumn (canonicalRank e) 1)).val=_
  rw [cycle_val_mod]
  change ((1+canonicalRank e)%(canonicalRank e+1)+1)%(canonicalRank e+1)=1%2^e
  rw [shifted_phase_succ (Nat.dvd_refl _), canonical_size]

theorem canonicalGenerator_rank : LaverGap.HasRank canonicalGenerator.value 0 := by
  intro e
  rw [canonicalGenerator_value]
  cases e with
  | zero => decide
  | succ e =>
    have hp : 2≤(2:Nat)^(e+1) := by
      have := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega : 1≤e+1)
      exact this
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2^(e+1))]
    omega

/-- This is precisely the ordinary first-row period unboundedness hypothesis,
    expressed using the actual exact period exponents. -/
def LT : Prop := canonicalGenerator.Good

def generatorGood (h : LT) : GoodRow := ⟨canonicalGenerator,h⟩

theorem generatorGood_nonidentity (h : LT) : generatorGood h≠GoodRow.one := by
  intro he
  have he' : canonicalGenerator=CoherentRows.one := congrArg Subtype.val he
  have hrank := canonicalGenerator_rank
  rw [he'] at hrank
  have hbad := (hrank 1).mp (CoherentRows.one_value _)
  omega

theorem generatorGood_cr (h : LT) : (generatorGood h).cr=0 :=
  LaverGap.rank_unique
    (canonicalGenerator.crit_rank ((generatorGood h).nonidentity (generatorGood_nonidentity h)))
    canonicalGenerator_rank

/-- Recursive right applications g, g*g, g*(g*g), ... . -/
def rightPower (h : LT) : Nat → GoodRow
  | 0 => generatorGood h
  | i+1 => (generatorGood h).app (rightPower h i)

/-- Critical orbit of the original generator. -/
noncomputable def kappa (h : LT) : Nat → Nat
  | 0 => 0
  | i+1 => (generatorGood h).J (kappa h i)

theorem rightPower_critical (h : LT) (i : Nat) :
    rightPower h i ≠ GoodRow.one ∧ (rightPower h i).cr=kappa h i := by
  induction i with
  | zero =>
    exact ⟨generatorGood_nonidentity h,generatorGood_cr h⟩
  | succ i ih =>
    have hh := canonicalGoodAlgebra.critical_app (generatorGood h) (rightPower h i) ih.1
    change (generatorGood h).app (rightPower h i) ≠ GoodRow.one ∧
      ((generatorGood h).app (rightPower h i)).cr=(generatorGood h).J (rightPower h i).cr at hh
    exact ⟨hh.1, by
      change ((generatorGood h).app (rightPower h i)).cr=(generatorGood h).J (kappa h i)
      rw [hh.2, ih.2]⟩

theorem kappa_step (h : LT) (i : Nat) : kappa h i<kappa h (i+1) := by
  induction i with
  | zero =>
    change 0<(generatorGood h).J 0
    have hm := canonicalGoodAlgebra.moves (generatorGood h) (generatorGood_nonidentity h) 0
    apply hm
    change (generatorGood h).cr≤0
    rw [generatorGood_cr]
    exact Nat.le_refl _
  | succ i ih =>
    exact (generatorGood h).strict_mono _ _ ih

theorem kappa_strict (h : LT) {i j : Nat} (hij : i<j) : kappa h i<kappa h j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i=j
    · rw [he]; exact kappa_step h j
    · exact Nat.lt_trans (ih (by omega)) (kappa_step h j)

theorem kappa_cofinal (h : LT) (i : Nat) : i≤kappa h i := by
  induction i with
  | zero => omega
  | succ i ih => have hh := kappa_step h i; omega

/-- The kth right power fixes all earlier critical ranks. -/
theorem rightPower_fixes (h : LT) {i j : Nat} (hj : j<i) :
    (rightPower h i).J (kappa h j)=kappa h j := by
  have hc := rightPower_critical h i
  apply canonicalGoodAlgebra.fixes (rightPower h i) hc.1
  change kappa h j<(rightPower h i).cr
  rw [hc.2]
  exact kappa_strict h hj

/-- Every later critical rank advances by exactly one under the kth right
    power. This is the orbit formula needed by the finite block calculation. -/
theorem rightPower_moves (h : LT) (i j : Nat) (hij : i≤j) :
    (rightPower h i).J (kappa h j)=kappa h (j+1) := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    have hj : j=(j-1)+1 := by omega
    have hs : i≤j-1 := by omega
    have he := canonicalGoodAlgebra.app_action (generatorGood h) (rightPower h i) (kappa h (j-1))
    change ((generatorGood h).app (rightPower h i)).J ((generatorGood h).J (kappa h (j-1)))=
      (generatorGood h).J ((rightPower h i).J (kappa h (j-1))) at he
    rw [ih _ hs] at he
    change (rightPower h (i+1)).J (kappa h ((j-1)+1))=kappa h (((j-1)+1)+1) at he
    rwa [← hj] at he

#print axioms generatorGood_cr
#print axioms rightPower_critical
#print axioms rightPower_moves
end LaverTools.FiniteLD.Doubling
