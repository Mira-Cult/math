namespace LaverTools.FiniteLD.Doubling

structure Phase (N : Nat) (row : Nat → Nat) where
  period : Nat
  pos : 0<period
  divides : period ∣ N
  repeats : ∀ k, row (k%period)=row k
  top : ∀ k, row k=N-1 ↔ k%period=period-1

theorem walk_mod {A : Type} (seed : A) (step : A → A)
    {p : Nat} (ret : walk seed step p=seed) (k : Nat) :
    walk seed step (k%p)=walk seed step k := by
  have shift (d : Nat) : walk seed step (p+d)=walk seed step d := by
    induction d with
    | zero => simpa [walk] using ret
    | succ d ih =>
      change step (walk seed step (p+d))=step (walk seed step d)
      exact congrArg step ih
  have shift' (d : Nat) : walk seed step (d+p)=walk seed step d := by
    simpa only [Nat.add_comm d p] using shift d
  have multiple (d j : Nat) : walk seed step (d+p*j)=walk seed step d := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, shift', ih]
  have e := multiple (k%p) (k/p)
  rw [Nat.mod_add_div] at e
  exact e.symm

theorem pred_mod_of_dvd {q M : Nat} (Mpos : 0<M) (d : q ∣ M) :
    (M-1)%q=q-1 := by
  obtain ⟨k,e⟩ := d
  rw [e]
  simpa only [Nat.zero_add, Nat.zero_mod] using
    (Nat.mul_sub_mod (x:=0) (n:=q) (p:=k) (by omega : 0<q*k))

def phaseOfHit {N a q : Nat} {low upper : Nat → Nat → Nat}
    (ha : a<2*N-1) (U : UpperRows N a low upper)
    (pos : 0<q) (divides : q ∣ (2*N))
    (hit : extension a upper (q-1)=2*N-1)
    (early : ∀ k<q-1, extension a upper k≠2*N-1) :
    Phase (2*N) (extension a upper) where
  period := q
  pos := pos
  divides := divides
  repeats := by
    have ret : extension a upper q=a+1 := by
      have eq : q=(q-1)+1 := by omega
      conv => lhs; rw [eq]
      change upper (extension a upper (q-1)) (a+1)=a+1
      rw [hit, U.top _ (by omega)]
    exact walk_mod _ _ ret
  top := by
    intro k
    have ret : extension a upper q=a+1 := by
      have eq : q=(q-1)+1 := by omega
      conv => lhs; rw [eq]
      change upper (extension a upper (q-1)) (a+1)=a+1
      rw [hit, U.top _ (by omega)]
    have per : extension a upper (k%q)=extension a upper k :=
      walk_mod (a+1) (fun x => upper x (a+1)) ret k
    rw [← per]
    refine ⟨?_,fun h => h ▸ hit⟩
    intro h
    have lt := Nat.mod_lt k pos
    by_cases e : k%q=q-1
    · exact e
    · exact False.elim (early _ (by omega) h)

theorem extension_phase {N a p : Nat} {low upper : Nat → Nat → Nat}
    (hN : 0<N) (hp : 0<p) (hd : p ∣ N) (ha : a<2*N-1)
    (U : UpperRows N a low upper)
    (oldPhase : ∀ k, walk ((a+1)%N) (fun x => low x ((a+1)%N)) k=N-1 ↔ k%p=p-1) :
    ∃ S : Phase (2*N) (extension a upper), S.period=p ∨ S.period=2*p := by
  rcases extension_first_stop hN hp ha U oldPhase with ⟨h,b⟩ | ⟨h,b⟩
  · exact ⟨phaseOfHit ha U hp (Nat.dvd_mul_left_of_dvd hd 2) h b, Or.inl rfl⟩
  · obtain ⟨j,e⟩ := hd
    have d : 2*p ∣ 2*N := ⟨j, by rw [e,Nat.mul_assoc]⟩
    exact ⟨phaseOfHit ha U (by omega) d h b, Or.inr rfl⟩

theorem phase_wrap {M : Nat} {row : Nat → Nat}
    (hM : 0<M) (S : Phase M row) : row (M-1)=M-1 :=
  (S.top _).mpr (pred_mod_of_dvd hM S.divides)

theorem extension_mod_projection {N a : Nat} {low upper : Nat → Nat → Nat}
    (ha : a<2*N-1) (U : UpperRows N a low upper)
    (S : Phase (2*N) (extension a upper)) (k : Nat) :
    extension a upper (k%S.period)%N =
      walk ((a+1)%N) (fun x => low x ((a+1)%N)) k := by
  rw [S.repeats, extension_projection ha U]

theorem extension_cyclic_recurrence {N a b : Nat} {low upper : Nat → Nat → Nat}
    (ha : a<2*N-1) (hb : b<2*N) (U : UpperRows N a low upper)
    (S : Phase (2*N) (extension a upper)) :
    extension a upper ((b+1)%(2*N))=upper (extension a upper b) (a+1) := by
  by_cases h : b+1<2*N
  · rw [Nat.mod_eq_of_lt h]
    rfl
  · have eq : b=2*N-1 := by omega
    have ht : extension a upper b=2*N-1 := eq ▸ phase_wrap (by omega) S
    rw [ht, U.top _ (by omega), show b+1=2*N by omega, Nat.mod_self]
    rfl

#print axioms extension_phase
#print axioms extension_mod_projection
#print axioms extension_cyclic_recurrence
end LaverTools.FiniteLD.Doubling
