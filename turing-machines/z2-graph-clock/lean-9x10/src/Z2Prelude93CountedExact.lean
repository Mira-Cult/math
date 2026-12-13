import Z2Prelude93WarmExact

namespace Z2CountedExact
open TMLib.Sparse TMLib.Stream Z2WarmExact

theorem scanRight {T : Table} (q : Nat) (a b : Int) (t : Int → Nat) (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x < b →
      T q (t x) = some ⟨t x,.right,.work q,none⟩) :
    Leg T (C q a t) (b-a).toNat (C q b t) [] := by
  have eq : ((b-a).toNat : Int) = b-a := Int.toNat_of_nonneg (by omega)
  have z := scan T q a t .right (b-a).toNat (by
    intro i hi
    have hz : atHead .right a i = a + i := rfl
    exact h _ (by rw [hz]; omega) (by rw [hz]; omega))
  rw [show atHead .right a (b-a).toNat = b by simp [atHead,eq] <;> omega] at z
  exact z

theorem scanLeft {T : Table} (q : Nat) (a b : Int) (t : Int → Nat) (hab : b ≤ a)
    (h : ∀ x, b < x → x ≤ a →
      T q (t x) = some ⟨t x,.left,.work q,none⟩) :
    Leg T (C q a t) (a-b).toNat (C q b t) [] := by
  have eq : ((a-b).toNat : Int) = a-b := Int.toNat_of_nonneg (by omega)
  have z := scan T q a t .left (a-b).toNat (by
    intro i hi
    have hz : atHead .left a i = a - i := rfl
    exact h _ (by rw [hz]; omega) (by rw [hz]; omega))
  rw [show atHead .left a (a-b).toNat = b by simp [atHead,eq] <;> omega] at z
  exact z

theorem kick {T : Table} {q q' a b : Nat} {h h' : Int} {t : Int → Nat}
    {d : Direction} (rr : t h = a)
    (row : T q a = some ⟨b,d,.work q',none⟩) (mv : d.move h = h') :
    Leg T (C q h t) 1 (C q' h' (patch t h b)) [] := by
  rw [← mv]
  exact one rr row

private theorem read3 (a : Nat) (h : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 5) :
    raw 3 a = some ⟨a,.left,.work 3,none⟩ := by
  rcases h with h | h | h | h <;> subst a <;> decide
private theorem read0 (a : Nat) (h : a = 1 ∨ a = 2 ∨ a = 3) :
    raw 0 a = some ⟨a,.right,.work 0,none⟩ := by
  rcases h with h | h | h <;> subst a <;> decide
private theorem read15 (a : Nat) (h : a = 3 ∨ a = 5) :
    raw 15 a = some ⟨a,.right,.work 15,none⟩ := by
  rcases h with h | h <;> subst a <;> decide

/-- One paid cutoff-stock burn, on the genuine stock/cursor read alphabet.
    All equalities bind whole tape, not just the cursor read. -/
theorem burn (t : Int → Nat) (h f x y : Int) (ord : h < f ∧ f ≤ x ∧ x < y)
    (stock : t x = 2) (header : t h = 6) (firstFive : f = x ∨ t f = 5)
    (left : ∀ z, h < z → z < x → t z = 1 ∨ t z = 2 ∨ t z = 3 ∨ t z = 5)
    (fromHeader : ∀ z, h < z → z < f → t z = 1 ∨ t z = 2 ∨ t z = 3)
    (fromFive : ∀ z, f < z → z < y → z ≠ x → t z = 3 ∨ t z = 5) :
    Leg raw (C 15 x t) (x+y-2*h).toNat
      (C 15 y (patch (patch t x 5) h 1)) [] := by
  let t₁ := patch t x 5
  let t₂ := patch t₁ h 1
  have a : Leg raw (C 15 x t) 1 (C 3 (x-1) t₁) [] :=
    kick (d:=.left) stock (by decide) rfl
  have b := scanLeft (T:=raw) 3 (x-1) h t₁ (by omega) (by
    intro z hz zx
    have e : z ≠ x := by omega
    rw [show t₁ z = t z by simp [t₁,patch,e]]
    exact read3 _ (left z hz (by omega)))
  have c : Leg raw (C 3 h t₁) 1 (C 0 (h+1) t₂) [] :=
    kick (d:=.right) (a:=6) (by simp [t₁,patch,show h ≠ x by omega,header]) (by decide) rfl
  have d := scanRight (T:=raw) 0 (h+1) f t₂ (by omega) (by
    intro z hz zf
    have e : z ≠ x := by omega
    have e' : z ≠ h := by omega
    rw [show t₂ z = t z by simp [t₂,t₁,patch,e,e']]
    exact read0 _ (fromHeader z (by omega) zf))
  have ft : t₂ f = 5 := by
    rcases firstFive with e | e
    · simp [t₂,t₁,patch,show x ≠ h by omega,e]
    · by_cases ee : f = x
      · simp [t₂,t₁,patch,show x ≠ h by omega,ee]
      · simp [t₂,t₁,patch,show f ≠ h by omega,ee,e]
  have e : Leg raw (C 0 f t₂) 1 (C 15 (f+1) t₂) [] := by
    have z := kick (d:=.right) (h':=f+1) ft
      (show raw 0 5 = some ⟨5,.right,.work 15,none⟩ by decide) rfl
    have eq : patch t₂ f 5 = t₂ := by rw [← ft]; exact patch_self _ _
    rwa [eq] at z
  have g := scanRight (T:=raw) 15 (f+1) y t₂ (by omega) (by
    intro z hz zy
    have zh : z ≠ h := by omega
    by_cases e : z = x
    · rw [show t₂ z = 5 by simp [t₂,t₁,patch,show x ≠ h by omega,e]]
      exact read15 _ (Or.inr rfl)
    · rw [show t₂ z = t z by simp [t₂,t₁,patch,zh,e]]
      exact read15 _ (fromFive z (by omega) zy e))
  have z := ((((a.comp b).comp c).comp d).comp e).comp g
  have eq : 1+(x-1-h).toNat+1+(f-(h+1)).toNat+1+(y-(f+1)).toNat = (x+y-2*h).toNat := by omega
  rw [eq] at z
  exact z

private theorem read1 (a : Nat) (h : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 5) :
    raw 1 a = some ⟨a,.left,.work 1,none⟩ := by
  rcases h with h | h | h | h <;> subst a <;> decide

/-- Counted-stock EOF issue, purchase of pivot, and exact owner redemption. -/
theorem redeem (t : Int → Nat) (p f E : Int) (ord : p < f ∧ f < E)
    (empty : t E = 0) (pivot : t p = 6) (stock : t f = 5)
    (left : ∀ z, p < z → z < E → t z = 1 ∨ t z = 2 ∨ t z = 3 ∨ t z = 5)
    (below : ∀ z, p < z → z < f → t z = 1 ∨ t z = 2 ∨ t z = 3)
    (above : ∀ z, f < z → z < E → t z = 3 ∨ t z = 5) :
    Leg raw (C 15 E t) (1+(2*(E-p)).toNat)
      (C 6 (E-1) (patch t p 27)) [] := by
  let t₁ := patch t E 31
  let t₂ := patch t₁ p 27
  have a : Leg raw (C 15 E t) 1 (C 1 (E-1) t₁) [] :=
    kick (d:=.left) empty (by decide) rfl
  have b := scanLeft (T:=raw) 1 (E-1) p t₁ (by omega) (by
    intro z zp zE
    have zne : z ≠ E := by omega
    rw [show t₁ z = t z by simp [t₁,patch,zne]]
    exact read1 _ (left z zp (by omega)))
  have c : Leg raw (C 1 p t₁) 1 (C 0 (p+1) t₂) [] :=
    kick (d:=.right) (a:=6) (by simp [t₁,patch,show p ≠ E by omega,pivot])
      (by decide) rfl
  have d := scanRight (T:=raw) 0 (p+1) f t₂ (by omega) (by
    intro z zp zf
    rw [show t₂ z = t z by simp [t₂,t₁,patch,show z ≠ p by omega,show z ≠ E by omega]]
    exact read0 _ (below z (by omega) zf))
  have ft : t₂ f = 5 := by
    simp [t₂,t₁,patch,show f ≠ p by omega,show f ≠ E by omega,stock]
  have e : Leg raw (C 0 f t₂) 1 (C 15 (f+1) t₂) [] := by
    have z := kick (d:=.right) (h':=f+1) ft
      (show raw 0 5 = some ⟨5,.right,.work 15,none⟩ by decide) rfl
    have eq : patch t₂ f 5 = t₂ := by rw [← ft]; exact patch_self _ _
    rwa [eq] at z
  have g := scanRight (T:=raw) 15 (f+1) E t₂ (by omega) (by
    intro z zf zE
    rw [show t₂ z = t z by simp [t₂,t₁,patch,show z ≠ p by omega,show z ≠ E by omega]]
    exact read15 _ (above z (by omega) zE))
  have j : Leg raw (C 15 E t₂) 1 (C 6 (E-1) (patch t p 27)) [] := by
    have z := kick (d:=.left) (t:=t₂) (h:=E) (h':=E-1) (a:=31)
      (by simp [t₂,t₁,patch,show E ≠ p by omega])
      (show raw 15 31 = some ⟨0,.left,.work 6,none⟩ by decide) rfl
    have eq : patch t₂ E 0 = patch t p 27 := by
      funext x
      by_cases hx : x = E
      · simp [patch,hx,show E ≠ p by omega,empty]
      · simp [t₂,t₁,patch,hx]
    rwa [eq] at z
  have z := ((((((a.comp b).comp c).comp d).comp e).comp g).comp j)
  rw [show 1+(E-1-p).toNat+1+(f-(p+1)).toNat+1+(E-(f+1)).toNat+1 =
      1+(2*(E-p)).toNat by omega] at z
  exact z

/-- Exact finite output for a family of certified successive burn seams, including the empty roster. -/
theorem roster {T : Table} (c : Nat → Config) (k : Nat → Nat) (m : Nat)
    (rows : ∀ i < m, Leg T (c i) (k i) (c (i+1)) []) :
    Leg T (c 0) ((List.range m).map k).sum (c m) [] := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    have a := ih (fun i hi => rows i (Nat.lt_trans hi (Nat.lt_succ_self m)))
    have b := rows m (Nat.lt_succ_self m)
    simpa [List.range_succ] using a.comp b

/-- Read-only compilation witness of the producer's ordered, counted stock.
    The fields are inequalities/reads, not assumptions of runtime success. -/
structure BurnAdmits (t : Int → Nat) (h f x y : Int) : Prop where
  ordered : h < f ∧ f ≤ x ∧ x < y
  stock : t x = 2
  header : t h = 6
  firstFive : f = x ∨ t f = 5
  left : ∀ z, h < z → z < x → t z = 1 ∨ t z = 2 ∨ t z = 3 ∨ t z = 5
  fromHeader : ∀ z, h < z → z < f → t z = 1 ∨ t z = 2 ∨ t z = 3
  fromFive : ∀ z, f < z → z < y → z ≠ x → t z = 3 ∨ t z = 5

def burnTape (t : Int → Nat) (headers stock : Nat → Int) : Nat → Int → Nat
  | 0 => t
  | i+1 => patch (patch (burnTape t headers stock i) (stock i) 5) (headers i) 1

theorem countedRoster (t : Int → Nat) (headers stock : Nat → Int) (m : Nat)
    (admits : ∀ i < m, BurnAdmits (burnTape t headers stock i)
      (headers i) (stock 0) (stock i) (stock (i+1))) :
    Leg raw (C 15 (stock 0) t)
      ((List.range m).map (fun i => (stock i+stock (i+1)-2*headers i).toNat)).sum
      (C 15 (stock m) (burnTape t headers stock m)) [] := by
  apply roster (fun i => C 15 (stock i) (burnTape t headers stock i))
  intro i hi
  have a := admits i hi
  exact burn _ _ _ _ _ a.ordered a.stock a.header a.firstFive a.left a.fromHeader a.fromFive

/-- Non-warm cutoff only; the warm predecessor 6 is intentionally excluded. -/
theorem nonWarmEntry (t : Int → Nat) (c x : Int) (ord : c < x)
    (cut : t c = 6) (prev : t (c-1) = 2 ∨ t (c-1) = 3)
    (leading : ∀ z, c < z → z < x → t z = 3) :
    Leg raw (C 12 c t) (3+(x-(c+1)).toNat) (C 15 x t) [] := by
  let u := patch t c 27
  have a : Leg raw (C 12 c t) 1 (C 25 (c-1) u) [] :=
    kick (d:=.left) cut (by decide) rfl
  have before : u (c-1) = t (c-1) := by
    simp [u,patch,show c-1 ≠ c by omega]
  have b : Leg raw (C 25 (c-1) u) 1 (C 25 c u) [] := by
    have row : raw 25 (u (c-1)) = some ⟨u (c-1),.right,.work 25,none⟩ := by
      rw [before]
      rcases prev with e | e <;> rw [e] <;> decide
    have z := kick (d:=.right) (h':=c) rfl row (by simp [Direction.move] <;> omega)
    rwa [patch_self] at z
  have d : Leg raw (C 25 c u) 1 (C 15 (c+1) t) [] := by
    have z := kick (d:=.right) (a:=27) (t:=u) (h':=c+1)
      (by simp [u,patch]) (show raw 25 27 = some ⟨6,.right,.work 15,none⟩ by decide) rfl
    have eq : patch u c 6 = t := by
      funext p
      by_cases e : p = c <;> simp [u,patch,e,cut]
    rwa [eq] at z
  have e := scanRight (T:=raw) 15 (c+1) x t (by omega) (by
    intro z zl zr
    rw [leading z (by omega) zr]
    decide)
  exact ((a.comp b).comp d).comp e

structure RedeemAdmits (t : Int → Nat) (p f E : Int) : Prop where
  ordered : p < f ∧ f < E
  empty : t E = 0
  pivot : t p = 6
  stock : t f = 5
  left : ∀ z, p < z → z < E → t z = 1 ∨ t z = 2 ∨ t z = 3 ∨ t z = 5
  below : ∀ z, p < z → z < f → t z = 1 ∨ t z = 2 ∨ t z = 3
  above : ∀ z, f < z → z < E → t z = 3 ∨ t z = 5

/-- Exact chart refinement of the stock flow, with only ordered producer read
    classes as premises. No local progress or event equality is assumed. -/
theorem countedStock (t : Int → Nat) (c p : Int) (headers stock : Nat → Int) (m : Nat)
    (ord : c < stock 0) (cut : t c = 6) (prev : t (c-1) = 2 ∨ t (c-1) = 3)
    (leading : ∀ z, c < z → z < stock 0 → t z = 3)
    (admits : ∀ i < m, BurnAdmits (burnTape t headers stock i)
      (headers i) (stock 0) (stock i) (stock (i+1)))
    (finish : RedeemAdmits (burnTape t headers stock m) p (stock 0) (stock m)) :
    Leg raw (C 12 c t)
      (3+(stock 0-(c+1)).toNat +
       ((List.range m).map (fun i => (stock i+stock (i+1)-2*headers i).toNat)).sum +
       (1+(2*(stock m-p)).toNat))
      (C 6 (stock m-1) (patch (burnTape t headers stock m) p 27)) [] :=
  ((nonWarmEntry t c (stock 0) ord cut prev leading).comp
    (countedRoster t headers stock m admits)).comp
    (redeem _ p (stock 0) (stock m) finish.ordered finish.empty finish.pivot finish.stock
      finish.left finish.below finish.above)

#print axioms countedStock
#print axioms nonWarmEntry
#print axioms countedRoster
#print axioms burn
#print axioms redeem
#print axioms roster
end Z2CountedExact
