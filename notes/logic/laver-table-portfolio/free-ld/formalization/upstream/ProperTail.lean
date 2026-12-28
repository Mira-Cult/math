namespace LaverTools.FiniteLD

theorem leastPositive (P : Nat → Prop) (N : Nat) (pos : 0<N) (hit : P N) :
    ∃ p, 0<p ∧ p≤N ∧ P p ∧ ∀ q, 0<q → q<p → ¬P q := by
  classical
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases h : ∃ q, 0<q ∧ q<N ∧ P q
    · obtain ⟨q,qpos,qlt,hq⟩ := h
      obtain ⟨p,ppos,ple,hp,early⟩ := ih q qlt qpos hq
      exact ⟨p,ppos,Nat.le_trans ple (Nat.le_of_lt qlt),hp,early⟩
    · exact ⟨N,pos,Nat.le_refl _,hit,fun q qpos qlt hq => h ⟨q,qpos,qlt,hq⟩⟩

theorem period_proper {n p : Nat} {op : Rank n → Rank n → Rank n}
    (law : Laws op) (a : Rank n) (ha : a.val<n) (hp : 0<p)
    (early : ∀ r, 0<r → r<p → op a (natColumn n r) ≠ op a (first n)) :
    p ≤ n-a.val := by
  let f (k : Nat) := op a (natColumn n k)
  have before : ∀ k, k<p → a.val+1+k ≤ (f k).val := by
    intro k kp
    induction k with
    | zero =>
      dsimp [f]
      rw [natColumn_zero, law.gen]
      simp [cycle, ha]
    | succ k ih =>
      let c := f k
      have cv := c.isLt
      have step : f (k+1) = op c (cycle a) := by
        dsimp [f, c]
        rw [natColumn_succ, recurrence law]
      have cn : c.val<n := by
        by_cases h : c.val<n
        · exact h
        ·
          have ce : c=top n := Fin.ext (by simp [top]; omega)
          rw [ce, top_row law (cycle a).val (cycle a).isLt, ← law.gen] at step
          exact False.elim (early (k+1) (by omega) kp step)
      have inc := growth law c (cycle a) cn
      have old := ih (by omega)
      change a.val+1+k ≤ c.val at old
      rw [step]
      omega
  have h := before (p-1) (by omega)
  have b := (f (p-1)).isLt
  omega

theorem actual_image {n : Nat} {op : Rank n → Rank n → Rank n}
    (law : Laws op) (a : Rank n) (ha : a.val<n) :
    ∃ m, m<n ∧ Nonempty (ImageRoster op a m) := by
  let P (k : Nat) : Prop := op a (natColumn n k)=op a (first n)
  have ret : P (n+1) := by simp [P, natColumn_wrap]
  obtain ⟨p,hp,_,hr,he⟩ := leastPositive P (n+1) (by omega) ret
  have le := period_proper law a ha hp he
  exact ⟨p-1,by omega,⟨rosterOfFirstReturn law a hp hr he⟩⟩

#print axioms period_proper
#print axioms actual_image
end LaverTools.FiniteLD

