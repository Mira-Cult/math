namespace LaverTools.FiniteLD

structure CompleteRecurrence {n : Nat} (op : Rank n → Rank n → Rank n) : Prop where
  gen : ∀ a, op a (first n)=cycle a
  leftTop : ∀ b, op (top n) b=b
  rightTop : ∀ a, op a (top n)=top n
  next : ∀ a b, op a (cycle b)=op (op a b) (cycle a)
  grows : ∀ a b, a.val<n → a.val<(op a b).val

theorem laws_of_recurrence {n} {op : Rank n → Rank n → Rank n}
    (R : CompleteRecurrence op) : Laws op := by
  refine ⟨R.gen, ?_⟩
  suffices H : ∀ d, ∀ a b : Rank n, (n-a.val)*(n+1)+(n-b.val)=d →
      ∀ k (hk : k<n+1), op a (op b ⟨k,hk⟩)=op (op a b) (op a ⟨k,hk⟩) by
    intro a b c
    exact H _ a b rfl c.val c.isLt
  intro d
  induction d using Nat.strongRecOn with
  | ind d prev =>
    intro a b hd k hk
    have av := a.isLt
    have bv := b.isLt
    by_cases ha : a.val<n
    · by_cases hb : b.val<n
      · induction k with
        | zero =>
          change op a (op b (first n))=op (op a b) (op a (first n))
          rw [R.gen, R.gen, R.next]
        | succ k ih =>
          let c : Rank n := ⟨k,by omega⟩
          have hc : c.val<n := by dsimp [c]; omega
          have cb := R.grows b c hb
          have ab := R.grows a b ha
          have ac := R.grows a c ha
          have x := (op b c).isLt
          have y := (op a b).isLt
          have z := (op a c).isLt
          have e : cycle c=⟨k+1,hk⟩ := by simp [cycle, hc, c]
          rw [← e]
          calc
            op a (op b (cycle c)) =
                op a (op (op b c) (cycle b)) := by rw [R.next b c]
            _ = op (op a (op b c)) (op a (cycle b)) :=
              prev ((n-a.val)*(n+1)+(n-(op b c).val)) (by omega) a (op b c) rfl
                (cycle b).val (cycle b).isLt
            _ = op (op (op a b) (op a c)) (op (op a b) (cycle a)) := by
              rw [ih c.isLt, R.next a b]
            _ = op (op a b) (op (op a c) (cycle a)) :=
              (prev ((n-(op a b).val)*(n+1)+(n-(op a c).val)) (by
                have e : n-(op a b).val+1 ≤ n-a.val := by omega
                have le := Nat.mul_le_mul_right (n+1) e
                rw [Nat.add_mul, Nat.one_mul] at le
                omega)
                (op a b) (op a c) rfl (cycle a).val (cycle a).isLt).symm
            _ = op (op a b) (op a (cycle c)) := by rw [R.next a c]
      · have eq : b=top n := Fin.ext (by simp [top]; omega)
        rw [eq, R.leftTop, R.rightTop, R.leftTop]
    · have eq : a=top n := Fin.ext (by simp [top]; omega)
      rw [eq, R.leftTop, R.leftTop, R.leftTop]

#print axioms laws_of_recurrence
end LaverTools.FiniteLD

