namespace LaverTools.FiniteLD

/-- Finite orbit factorization of a genuine left image, without a chosen inverse. -/
structure ImageRoster {n : Nat} (op : Rank n → Rank n → Rank n)
    (a : Rank n) (m : Nat) where
  emb : Rank m → Rank n
  inj : ∀ {i j}, emb i = emb j → i = j
  orbit : ∀ k, emb (natColumn m k) = op a (natColumn n k)

theorem natColumn_val {n : Nat} (x : Rank n) : natColumn n x.val = x := by
  exact Fin.ext (Nat.mod_eq_of_lt x.isLt)

/-- Produce an ID by applying the paid table on input representatives and
reducing its output index. Neither choice nor a search over the range. -/
def ImageRoster.product {n m : Nat} {op : Rank n → Rank n → Rank n}
    {a : Rank n} (_S : ImageRoster op a m) (i j : Rank m) : Rank m :=
  natColumn m (op (natColumn n i.val) (natColumn n j.val)).val

theorem ImageRoster.emb_product {n m : Nat} {op : Rank n → Rank n → Rank n}
    {a : Rank n} (S : ImageRoster op a m) (law : Laws op) (i j : Rank m) :
    S.emb (S.product i j) = op (S.emb i) (S.emb j) := by
  have ei : S.emb i = op a (natColumn n i.val) := by
    simpa only [natColumn_val] using S.orbit i.val
  have ej : S.emb j = op a (natColumn n j.val) := by
    simpa only [natColumn_val] using S.orbit j.val
  unfold ImageRoster.product
  rw [S.orbit, natColumn_val, ei, ej, law.ld]

theorem ImageRoster.laws {n m : Nat} {op : Rank n → Rank n → Rank n}
    {a : Rank n} (S : ImageRoster op a m) (law : Laws op) :
    Laws S.product := by
  constructor
  · intro i
    apply S.inj
    have ei : S.emb i = op a (natColumn n i.val) := by
      simpa only [natColumn_val] using S.orbit i.val
    have ef : S.emb (first m) = op a (first n) := by
      simpa only [natColumn_zero] using S.orbit 0
    have ec : S.emb (cycle i) = op a (cycle (natColumn n i.val)) := by
      simpa only [natColumn_succ, natColumn_val] using S.orbit (i.val+1)
    rw [S.emb_product law, ei, ef, ec, law.gen]
    exact (recurrence law a (natColumn n i.val)).symm
  · intro i j k
    apply S.inj
    simp only [S.emb_product law]
    exact law.ld _ _ _

/-- Every old column whose rank is a multiple of the image width has the
first-column value. -/
theorem ImageRoster.column_alias {n m : Nat} {op : Rank n → Rank n → Rank n}
    {a b : Rank n} (S : ImageRoster op a m) (hd : (m+1) ∣ b.val) :
    op a b = op a (first n) := by
  have eq : natColumn m b.val = first m := by
    apply Fin.ext
    exact Nat.dvd_iff_mod_eq_zero.mp hd
  have q := S.orbit b.val
  rw [eq, natColumn_val] at q
  have z := S.orbit 0
  rw [natColumn_zero, natColumn_zero] at z
  exact q.symm.trans z

theorem ImageRoster.width_dvd {n m : Nat} {op : Rank n → Rank n → Rank n}
    {a : Rank n} (S : ImageRoster op a m) : (m+1) ∣ n+1 := by
  have t := S.orbit (n+1)
  rw [natColumn_wrap] at t
  have z := S.orbit 0
  rw [natColumn_zero, natColumn_zero] at z
  exact Nat.dvd_iff_mod_eq_zero.mpr (congrArg Fin.val (S.inj (t.trans z.symm)))

#print axioms ImageRoster.laws
#print axioms ImageRoster.column_alias
#print axioms ImageRoster.width_dvd

end LaverTools.FiniteLD
