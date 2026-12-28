namespace LaverTools.FiniteLD

/-- Row period in the classical rank (column label minus one) coordinates.
    Equality of row values is exactly equality of phases. -/
structure ExactRowPeriod {n : Nat} (op : Rank n → Rank n → Rank n)
    (a : Rank n) (p : Nat) : Prop where
  pos : 0 < p
  divides : p ∣ (n+1)
  phase : ∀ k, (op a (natColumn n k)).val = n ↔ k%p = p-1
  equal : ∀ k l, op a (natColumn n k) = op a (natColumn n l) ↔ k%p = l%p

theorem exact_dyadic_row {e n : Nat} {op : Rank n → Rank n → Rank n}
    (law : Laws op) (size : n+1 = 2^e) (a : Rank n) :
    ∃ s, s ≤ e ∧ ExactRowPeriod op a (2^s) := by
  by_cases ha : a.val < n
  · obtain ⟨m, _, ⟨S⟩⟩ := actual_image law a ha
    obtain ⟨s, hs⟩ := dyadic_necessary m S.product (S.laws law)
    have hd := S.width_dvd
    rw [hs, size] at hd
    have hse := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2:Nat))).mp hd
    refine ⟨s, hse, ?_⟩
    rw [← hs]
    refine ⟨Nat.zero_lt_succ _, S.width_dvd, S.phase_top law ha, ?_⟩
    intro k l
    rw [← S.orbit k, ← S.orbit l]
    exact ⟨fun eq => congrArg Fin.val (S.inj eq),
      fun eq => congrArg S.emb (Fin.ext eq)⟩
  · have hat : a = top n := Fin.ext (by have h := a.isLt; simp [top]; omega)
    refine ⟨e, Nat.le_refl _, ?_⟩
    rw [← size, hat]
    refine ⟨Nat.zero_lt_succ _, Nat.dvd_refl _, ?_, ?_⟩
    · intro k
      rw [top_row law]
      change k%(n+1) = n ↔ k%(n+1) = n+1-1
      simp
    · intro k l
      rw [top_row law, top_row law]
      exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩

/-- Exact first top hit, including the identity row. -/
theorem ExactRowPeriod.first_top {n p : Nat} {op : Rank n → Rank n → Rank n}
    {a : Rank n} (P : ExactRowPeriod op a p) :
    (op a (natColumn n (p-1))).val = n ∧
    ∀ k<p-1, (op a (natColumn n k)).val ≠ n := by
  constructor
  · exact (P.phase _).mpr (Nat.mod_eq_of_lt (by have := P.pos; omega))
  · intro k hk h
    have he := (P.phase k).mp h
    rw [Nat.mod_eq_of_lt (by have := P.pos; omega)] at he
    omega

theorem first_top_unique {f : Nat → Nat} {n p q : Nat}
    (hp : 0 < p) (hq : 0 < q)
    (hP : f (p-1)=n ∧ ∀ k<p-1, f k≠n)
    (hQ : f (q-1)=n ∧ ∀ k<q-1, f k≠n) : p=q := by
  by_cases h : p<q
  · exact False.elim (hQ.2 _ (by omega) hP.1)
  · by_cases h' : q<p
    · exact False.elim (hP.2 _ (by omega) hQ.1)
    · omega

namespace Doubling

/-- The adjacent projection of the row maps its first-top phase, and the
    upper row grows before its first top hit.  Thus actual row periods
    satisfy the stay-or-double law. -/
theorem exact_row_period_adjacent {n p q : Nat}
    {op : Rank n → Rank n → Rank n} (L : Laws op)
    (a : Rank (2*(n+1)-1))
    (P : ExactRowPeriod op (natColumn n a.val) p)
    (Q : ExactRowPeriod (doubleOp (n+1)) a q) :
    q=p ∨ q=2*p := by
  let N := n+1
  let f (k : Nat) := (doubleOp N a (natColumn (2*N-1) k)).val
  have hw : 2*N-1+1=2*N := by omega
  have rr : ∀ k, f k < 2*N := by
    intro k
    have h := (doubleOp N a (natColumn (2*N-1) k)).isLt
    exact Nat.lt_of_lt_of_eq h hw
  have phase : ∀ k, f k%N=N-1 ↔ k%p=p-1 := by
    intro k
    dsimp [f]
    rw [double_projection L]
    unfold oldLow
    have hdiv : n+1 ∣ 2*(n+1)-1+1 := by
      rw [show 2*(n+1)-1+1=2*(n+1) by omega, Nat.mul_comm]
      exact ⟨2,rfl⟩
    have he : natColumn n (natColumn (2*N-1) k).val = natColumn n k :=
      Fin.ext (Nat.mod_mod_of_dvd _ hdiv)
    rw [he]
    exact P.phase k
  have grow : ∀ k, f k<2*N-1 → f k<f (k+1) := by
    intro k hk
    have L' := doubling L
    by_cases aa : a.val<2*N-1
    · have h := recurrence L' a (natColumn (2*N-1) k)
      have hm := growth L' (doubleOp N a (natColumn (2*N-1) k)) (cycle a) hk
      rw [← h, ← natColumn_succ] at hm
      exact hm
    · have av := a.isLt
      have eq : a=top (2*N-1) := Fin.ext (by simp [top]; omega)
      have ht : f k=(natColumn (2*N-1) k).val := by
        dsimp [f]; rw [eq, top_row L']
      have ht' : f (k+1)=(natColumn (2*N-1) (k+1)).val := by
        dsimp [f]; rw [eq, top_row L']
      rw [ht, ht', natColumn_succ]
      rw [ht] at hk
      simp [cycle, hk]
  rcases first_stop_stay_or_double (N:=N) (p:=p) (by omega) P.pos f rr phase grow with hp | hp
  · exact Or.inl (first_top_unique Q.pos P.pos Q.first_top hp)
  · exact Or.inr (first_top_unique Q.pos (by have := P.pos; omega) Q.first_top hp)

/-- Adjacent dyadic exponents do not decrease or increase by more than one. -/
theorem exact_row_exponent_adjacent {n r s : Nat}
    {op : Rank n → Rank n → Rank n} (L : Laws op)
    (a : Rank (2*(n+1)-1))
    (P : ExactRowPeriod op (natColumn n a.val) (2^r))
    (Q : ExactRowPeriod (doubleOp (n+1)) a (2^s)) :
    s=r ∨ s=r+1 := by
  have hpow {i j : Nat} (h : (2:Nat)^i=2^j) : i=j := by
    have h1 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2:Nat))).mp
      (show (2:Nat)^i ∣ 2^j by rw [h]; exact Nat.dvd_refl _)
    have h2 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2:Nat))).mp
      (show (2:Nat)^j ∣ 2^i by rw [h]; exact Nat.dvd_refl _)
    omega
  rcases exact_row_period_adjacent L a P Q with h | h
  · exact Or.inl (hpow h)
  · apply Or.inr
    apply hpow
    rw [h, Nat.pow_succ, Nat.mul_comm]

theorem canonical_exact_period (e : Nat) (a : Rank (canonicalRank e)) :
    ∃ s, s ≤ e ∧ ExactRowPeriod (canonical e) a (2^s) :=
  exact_dyadic_row (canonical_laws e) (canonical_size e) a

theorem canonical_exact_adjacent {e r s : Nat} (a : Rank (canonicalRank (e+1)))
    (P : ExactRowPeriod (canonical e) (natColumn (canonicalRank e) a.val) (2^r))
    (Q : ExactRowPeriod (canonical (e+1)) a (2^s)) :
    s=r ∨ s=r+1 :=
  exact_row_exponent_adjacent (canonical_laws e) a P Q

#print axioms canonical_exact_period
#print axioms canonical_exact_adjacent
end Doubling
end LaverTools.FiniteLD
