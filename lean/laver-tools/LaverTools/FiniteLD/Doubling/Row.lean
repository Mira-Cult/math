import Init

/-! Local higher-row interface, projection, least top hit, and exact wrap. -/


namespace LaverTools.FiniteLD.Doubling

def walk {A : Type} (seed : A) (step : A → A) : Nat → A
  | 0 => seed
  | k+1 => step (walk seed step k)

/-- Only the visited upper rows need to agree with the projected step. -/
theorem walk_projection {A B : Type}
    (project : A → B) (a : A) (b : B) (advance : A → A) (old : B → B)
    (start : project a=b)
    (valid : A → Prop) (visits : ∀ k, valid (walk a advance k))
    (upperStep : ∀ x, valid x → project (advance x)=old (project x)) :
    ∀ k, project (walk a advance k)=walk b old k := by
  intro k
  induction k with
  | zero => exact start
  | succ k ih =>
    change project (advance (walk a advance k))=old (walk b old k)
    rw [upperStep _ (visits k), ih]

/-- A doubly wide rank at the old top residue is in one of just two cells. -/
theorem top_residue {N x : Nat} (hN : 0<N) (hx : x<2*N) :
    x%N=N-1 ↔ x=N-1 ∨ x=2*N-1 := by
  have shift : ∀ k<N, (N+k)%N=k := by
    intro k hk
    rw [Nat.add_mod, Nat.mod_self, Nat.mod_eq_of_lt hk, Nat.zero_add, Nat.mod_eq_of_lt hk]
  constructor
  · intro he
    by_cases low : x<N
    · left
      simpa only [Nat.mod_eq_of_lt low] using he
    · right
      have e : x=N+(x-N) := by omega
      have hb : x-N<N := by omega
      rw [e, shift _ hb] at he
      omega
  · intro h
    rcases h with e | e
    · rw [e, Nat.mod_eq_of_lt (by omega)]
    · have eq : x=N+(N-1) := by omega
      rw [eq, shift _ (by omega)]

theorem phase_before_second {p k : Nat} (hp : 0<p)
    (hk : k<2*p-1) (h : k%p=p-1) : k=p-1 := by
  have hx : k<2*p := by omega
  rcases (top_residue hp hx).mp h with l | r
  · exact l
  · omega

/-- Lifted first period: 0-based hit at p−1 or 2p−1.
The modulo hypothesis comes from old-row projection, strictness from the
already committed higher rows. Neither hypothesis claims LD of the new row. -/
theorem first_stop_stay_or_double {N p : Nat} (hN : 0<N) (hp : 0<p)
    (r : Nat → Nat) (range : ∀ k, r k < 2*N)
    (phase : ∀ k, r k % N = N-1 ↔ k%p=p-1)
    (grow : ∀ k, r k < 2*N-1 → r k < r (k+1)) :
    (r (p-1)=2*N-1 ∧ ∀ k<p-1, r k≠2*N-1) ∨
    (r (2*p-1)=2*N-1 ∧ ∀ k<2*p-1, r k≠2*N-1) := by
  have residueOfTop (k : Nat) (ht : r k=2*N-1) : k%p=p-1 :=
    (phase k).mp ((top_residue hN (range k)).mpr (Or.inr ht))
  have e : (p-1)%p=p-1 := Nat.mod_eq_of_lt (by omega)
  have first := (top_residue hN (range (p-1))).mp ((phase _).mpr e)
  rcases first with low | high
  · right
    have before : ∀ k<2*p-1, r k≠2*N-1 := by
      intro k hk ht
      have eq := phase_before_second hp hk (residueOfTop k ht)
      rw [eq, low] at ht
      omega
    have band : ∀ j, p+j≤2*p-1 → N≤r (p+j) := by
      intro j hj
      induction j with
      | zero =>
        have g := grow (p-1) (by omega)
        rw [low, show p-1+1=p by omega] at g
        change N≤r p
        omega
      | succ j ih =>
        have prior := ih (by omega)
        have klt : p+j<2*p-1 := by omega
        have no := before (p+j) klt
        have bound := range (p+j)
        have g := grow (p+j) (by omega)
        change N≤r (p+j+1)
        omega
    have upper := band (p-1) (by omega)
    rw [show p+(p-1)=2*p-1 by omega] at upper
    have phase₂ : (2*p-1)%p=p-1 :=
      (top_residue hp (by omega)).mpr (Or.inr rfl)
    have hit := (top_residue hN (range (2*p-1))).mp ((phase _).mpr phase₂)
    exact ⟨hit.resolve_left (by omega), before⟩
  · left
    refine ⟨high,?_⟩
    intro k hk ht
    have eq := residueOfTop k ht
    rw [Nat.mod_eq_of_lt (by omega)] at eq
    omega


/-- The rows strictly above a are supplied only on admissible pairs. -/
structure UpperRows (N a : Nat) (low upper : Nat → Nat → Nat) : Prop where
  bound : ∀ c b, a<c → c<2*N → b<2*N → upper c b<2*N
  growth : ∀ c b, a<c → c<2*N-1 → b<2*N → c<upper c b
  top : ∀ b, b<2*N → upper (2*N-1) b=b
  projection : ∀ c b, a<c → c<2*N → b<2*N →
    upper c b % N=low (c%N) (b%N)

def extension (a : Nat) (upper : Nat → Nat → Nat) : Nat → Nat :=
  walk (a+1) (fun x => upper x (a+1))

theorem extension_range {N a : Nat} {low upper : Nat → Nat → Nat}
    (ha : a<2*N-1) (U : UpperRows N a low upper) :
    ∀ k, a<extension a upper k ∧ extension a upper k<2*N := by
  intro k
  induction k with
  | zero =>
    change a<a+1 ∧ a+1<2*N
    omega
  | succ k ih =>
    change a<upper (extension a upper k) (a+1) ∧
      upper (extension a upper k) (a+1)<2*N
    have hb : a+1<2*N := by omega
    refine ⟨?_, U.bound _ _ ih.1 ih.2 hb⟩
    by_cases h : extension a upper k < 2*N-1
    · exact Nat.lt_trans ih.1 (U.growth _ _ ih.1 h hb)
    · have eq : extension a upper k=2*N-1 := by have z := ih.2; omega
      rw [eq, U.top _ hb]
      omega

theorem extension_projection {N a : Nat} {low upper : Nat → Nat → Nat}
    (ha : a<2*N-1) (U : UpperRows N a low upper) (k : Nat) :
    extension a upper k % N =
      walk ((a+1)%N) (fun x => low x ((a+1)%N)) k := by
  exact walk_projection (·%N) (a+1) ((a+1)%N) (fun x => upper x (a+1))
    (fun x => low x ((a+1)%N)) rfl (fun x => a<x ∧ x<2*N)
    (extension_range ha U)
    (fun x hx => U.projection x _ hx.1 hx.2 (by omega)) k

theorem extension_first_stop {N a p : Nat} {low upper : Nat → Nat → Nat}
    (hN : 0<N) (hp : 0<p) (ha : a<2*N-1) (U : UpperRows N a low upper)
    (oldPhase : ∀ k, walk ((a+1)%N) (fun x => low x ((a+1)%N)) k=N-1 ↔ k%p=p-1) :
    (extension a upper (p-1)=2*N-1 ∧ ∀ k<p-1, extension a upper k≠2*N-1) ∨
    (extension a upper (2*p-1)=2*N-1 ∧ ∀ k<2*p-1, extension a upper k≠2*N-1) := by
  apply first_stop_stay_or_double hN hp (extension a upper)
  · intro k
    exact (extension_range ha U k).2
  · intro k
    rw [extension_projection ha U]
    exact oldPhase k
  · intro k hk
    change extension a upper k < upper (extension a upper k) (a+1)
    exact U.growth _ _ (extension_range ha U k).1 hk (by omega)


end LaverTools.FiniteLD.Doubling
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

end LaverTools.FiniteLD.Doubling
