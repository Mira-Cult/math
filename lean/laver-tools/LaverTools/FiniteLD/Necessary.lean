import LaverTools.FiniteLD.Image

/-! Every finite cyclic LD operation has dyadic cardinality. -/

namespace LaverTools.FiniteLD

theorem odd_factor (N : Nat) (hn : 0<N) :
    ∃ e r : Nat, N=2^e*r ∧ r%2=1 := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases h : N%2=0
    · have d : 2*(N/2)=N := by
        have eq := Nat.mod_add_div N 2
        omega
      obtain ⟨e,r,eq,odd⟩ := ih (N/2) (Nat.div_lt_self hn (by decide)) (by omega)
      refine ⟨e+1,r,?_,odd⟩
      calc
        N = 2*(N/2) := d.symm
        _ = 2*(2^e*r) := congrArg (2*·) eq
        _ = 2^(e+1)*r := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm 2 (2^e)]
    · exact ⟨0,N,by simp,by omega⟩

/-- A finite cyclic LD operation has cardinality a power of two. -/
theorem dyadic_necessary : ∀ n, ∀ op : Rank n → Rank n → Rank n,
    Laws op → ∃ e, n+1=2^e := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro op law
    obtain ⟨e,r,N,odd⟩ := odd_factor (n+1) (by omega)
    by_cases one : r=1
    · exact ⟨e,by simpa [one] using N⟩
    let B := 2^e
    have bp : 0<B := Nat.pow_pos (by decide)
    change n+1=B*r at N
    have h3 : 3≤r := by omega
    have small : 2*B<n+1 := by
      have hh := Nat.mul_le_mul_left B h3
      rw [← N] at hh
      omega
    have near : B ∣ n+1 := ⟨r,N⟩
    have nod : ¬(2*B) ∣ n+1 := by
      intro d
      rw [N, Nat.mul_comm 2 B] at d
      have q := (Nat.mul_dvd_mul_iff_left bp).mp d
      have z := Nat.dvd_iff_mod_eq_zero.mp q
      omega
    exfalso
    apply nod
    apply double_period_obstruction law bp small near
    intro c hc b hb
    obtain ⟨m,lower,⟨S⟩⟩ := actual_image law c hc
    obtain ⟨k,K⟩ := ih m lower S.product (S.laws law)
    have per := S.width_dvd
    have ke : k≤e := by
      by_cases ok : k≤e
      · exact ok
      · exfalso
        apply nod
        have h : 2^(e+1) ∣ 2^k := Nat.pow_dvd_pow 2 (by omega)
        rw [← K] at h
        have h' := Nat.dvd_trans h per
        simpa [Nat.pow_succ, Nat.mul_comm, B] using h'
    have d : (m+1) ∣ B := by rw [K]; exact Nat.pow_dvd_pow 2 ke
    exact S.column_alias (Nat.dvd_trans d hb)

end LaverTools.FiniteLD

