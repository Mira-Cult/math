import Z2Split20Cold
namespace Z2Split20Stock
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Split20Cold
local notation "raw17" => Z2Split20Cold.raw
local notation "scan" => Z2WarmExact.scan raw17
theorem kick {q q' a b : Nat} {h h' : Int} {t : Int→Nat} {d : Direction}
    (rr : t h=a) (row : raw17 q a=some ⟨b,d,.work q',none⟩) (mv : d.move h=h') :
    Trace (C q h t) 1 (C q' h' (patch t h b)) [] := by
  rw [←mv]
  exact one rr row

theorem scanRight (q : Nat) (a b : Int) (t : Int → Nat) (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x < b →
      raw17 q (t x) = some ⟨t x,.right,.work q,none⟩) :
    Trace (C q a t) (b-a).toNat (C q b t) [] := by
  have eq : ((b-a).toNat : Int) = b-a := Int.toNat_of_nonneg (by omega)
  have z := scan q a t .right (b-a).toNat (by
    intro i hi
    have hz : atHead .right a i = a + i := rfl
    exact h _ (by rw [hz]; omega) (by rw [hz]; omega))
  rw [show atHead .right a (b-a).toNat = b by simp [atHead,eq]] at z
  exact z

theorem scanLeft (q : Nat) (a b : Int) (t : Int → Nat) (hab : b ≤ a)
    (h : ∀ x, b < x → x ≤ a →
      raw17 q (t x) = some ⟨t x,.left,.work q,none⟩) :
    Trace (C q a t) (a-b).toNat (C q b t) [] := by
  have eq : ((a-b).toNat : Int) = a-b := Int.toNat_of_nonneg (by omega)
  have z := scan q a t .left (a-b).toNat (by
    intro i hi
    have hz : atHead .left a i = a - i := rfl
    exact h _ (by rw [hz]; omega) (by rw [hz]; omega))
  rw [show atHead .left a (a-b).toNat = b by simp [atHead,eq]] at z
  exact z


theorem roster (c : Nat→Config) (cost : Nat→Nat) (n : Nat)
    (rows : ∀ i<n, Trace (c i) (cost i) (c (i+1)) []) :
    Trace (c 0) (((List.range n).map cost).sum) (c n) [] := by
  induction n with
  | zero =>
      simp only [List.range_zero,List.map_nil,List.sum_nil]
      exact ⟨rfl,rfl⟩
  | succ n ih =>
      have x := (ih (fun i p=>rows i (by omega))).comp (rows n (by omega))
      simpa [List.range_succ] using x

private theorem read3 (a : Nat) (h : a = 2 ∨ a = 1 ∨ a = 3 ∨ a = 4) :
    raw17 10 a = some ⟨a,.left,.work 10,none⟩ := by
  rcases h with h | h | h | h <;> subst a <;> decide
private theorem read0 (a : Nat) (h : a = 2 ∨ a = 1 ∨ a = 3) :
    raw17 4 a = some ⟨a,.right,.work 4,none⟩ := by
  rcases h with h | h | h <;> subst a <;> decide
private theorem read15 (a : Nat) (h : a = 3 ∨ a = 4) :
    raw17 13 a = some ⟨a,.right,.work 13,none⟩ := by
  rcases h with h | h <;> subst a <;> decide

/-- One paid cutoff-stock burn, on the genuine stock/cursor read alphabet.
    All equalities bind whole tape, not just the cursor read. -/
theorem burnSafe (t : Int → Nat) (h f x y : Int) (ord : h < f ∧ f ≤ x ∧ x < y)
    (stock : t x = 12) (header : t h = 7) (firstFive : f = x ∨ t f = 4)
    (left : ∀ z, h < z → z < x → t z = 2 ∨ t z = 1 ∨ t z = 3 ∨ t z = 4)
    (fromHeader : ∀ z, h < z → z < f → t z = 2 ∨ t z = 1 ∨ t z = 3)
    (fromFive : ∀ z, f < z → z < y → z ≠ x → t z = 3 ∨ t z = 4) :
    Trace (C 13 x t) (x+y-2*h).toNat
      (C 13 y (patch (patch t x 4) h 2)) [] := by
  let t₁ := patch t x 4
  let t₂ := patch t₁ h 2
  have a : Trace (C 13 x t) 1 (C 10 (x-1) t₁) [] :=
    kick (d:=.left) stock (by decide) rfl
  have b := scanLeft 10 (x-1) h t₁ (by omega) (by
    intro z hz zx
    have e : z ≠ x := by omega
    rw [show t₁ z = t z by simp [t₁,patch,e]]
    exact read3 _ (left z hz (by omega)))
  have c : Trace (C 10 h t₁) 1 (C 4 (h+1) t₂) [] :=
    kick (d:=.right) (a:=7) (by simp [t₁,patch,show h ≠ x by omega,header]) (by decide) rfl
  have d := scanRight 4 (h+1) f t₂ (by omega) (by
    intro z hz zf
    have e : z ≠ x := by omega
    have e' : z ≠ h := by omega
    rw [show t₂ z = t z by simp [t₂,t₁,patch,e,e']]
    exact read0 _ (fromHeader z (by omega) zf))
  have ft : t₂ f = 4 := by
    rcases firstFive with e | e
    · simp [t₂,t₁,patch,show x ≠ h by omega,e]
    · by_cases ee : f = x
      · simp [t₂,t₁,patch,show x ≠ h by omega,ee]
      · simp [t₂,t₁,patch,show f ≠ h by omega,ee,e]
  have e : Trace (C 4 f t₂) 1 (C 13 (f+1) t₂) [] := by
    have z := kick (d:=.right) (h':=f+1) ft
      (show raw17 4 4 = some ⟨4,.right,.work 13,none⟩ by decide) rfl
    have eq : patch t₂ f 4 = t₂ := by rw [← ft]; exact patch_self _ _
    rwa [eq] at z
  have g := scanRight 13 (f+1) y t₂ (by omega) (by
    intro z hz zy
    have zh : z ≠ h := by omega
    by_cases e : z = x
    · rw [show t₂ z = 4 by simp [t₂,t₁,patch,show x ≠ h by omega,e]]
      exact read15 _ (Or.inr rfl)
    · rw [show t₂ z = t z by simp [t₂,t₁,patch,zh,e]]
      exact read15 _ (fromFive z (by omega) zy e))
  have z := ((((a.comp b).comp c).comp d).comp e).comp g
  have eq : 1+(x-1-h).toNat+1+(f-(h+1)).toNat+1+(y-(f+1)).toNat = (x+y-2*h).toNat := by omega
  rw [eq] at z
  exact z

private theorem read1 (a : Nat) (h : a = 2 ∨ a = 1 ∨ a = 3 ∨ a = 4) :
    raw17 112 a = some ⟨a,.left,.work 112,none⟩ := by
  rcases h with h | h | h | h <;> subst a <;> decide

/-- Counted-stock EOF issue, purchase of pivot, and exact owner redemption. -/
theorem redeemSafe (t : Int → Nat) (p f E : Int) (ord : p < f ∧ f < E)
    (empty : t E = 0) (pivot : t p = 7) (stock : t f = 4)
    (left : ∀ z, p < z → z < E → t z = 2 ∨ t z = 1 ∨ t z = 3 ∨ t z = 4)
    (below : ∀ z, p < z → z < f → t z = 2 ∨ t z = 1 ∨ t z = 3)
    (above : ∀ z, f < z → z < E → t z = 3 ∨ t z = 4) :
    Trace (C 13 E (patch t E 9)) (1+(2*(E-p)).toNat)
      (C 17 (E-1) (patch t p 8)) [] := by
  let t₁ := patch t E 10
  let t₂ := patch t₁ p 8
  have a : Trace (C 13 E (patch t E 9)) 1 (C 112 (E-1) t₁) [] := by
    have z := kick (d:=.left) (h':=E-1) (show patch t E 9 E=9 by simp [patch])
      (show raw17 13 9 = some ⟨10,.left,.work 112,none⟩ by decide) rfl
    have ek : patch (patch t E 9) E 10=t₁ := by
      funext x; by_cases eq : x=E <;> simp [patch,t₁,eq]
    rwa [ek] at z
  have b := scanLeft 112 (E-1) p t₁ (by omega) (by
    intro z zp zE
    have zne : z ≠ E := by omega
    rw [show t₁ z = t z by simp [t₁,patch,zne]]
    exact read1 _ (left z zp (by omega)))
  have c : Trace (C 112 p t₁) 1 (C 4 (p+1) t₂) [] :=
    kick (d:=.right) (a:=7) (by simp [t₁,patch,show p ≠ E by omega,pivot])
      (by decide) rfl
  have d := scanRight 4 (p+1) f t₂ (by omega) (by
    intro z zp zf
    rw [show t₂ z = t z by simp [t₂,t₁,patch,show z ≠ p by omega,show z ≠ E by omega]]
    exact read0 _ (below z (by omega) zf))
  have ft : t₂ f = 4 := by
    simp [t₂,t₁,patch,show f ≠ p by omega,show f ≠ E by omega,stock]
  have e : Trace (C 4 f t₂) 1 (C 13 (f+1) t₂) [] := by
    have z := kick (d:=.right) (h':=f+1) ft
      (show raw17 4 4 = some ⟨4,.right,.work 13,none⟩ by decide) rfl
    have eq : patch t₂ f 4 = t₂ := by rw [← ft]; exact patch_self _ _
    rwa [eq] at z
  have g := scanRight 13 (f+1) E t₂ (by omega) (by
    intro z zf zE
    rw [show t₂ z = t z by simp [t₂,t₁,patch,show z ≠ p by omega,show z ≠ E by omega]]
    exact read15 _ (above z (by omega) zE))
  have j : Trace (C 13 E t₂) 1 (C 17 (E-1) (patch t p 8)) [] := by
    have z := kick (d:=.left) (t:=t₂) (h:=E) (h':=E-1) (a:=10)
      (by simp [t₂,t₁,patch,show E ≠ p by omega])
      (show raw17 13 10 = some ⟨0,.left,.work 17,none⟩ by decide) rfl
    have eq : patch t₂ E 0 = patch t p 8 := by
      funext x
      by_cases hx : x = E
      · simp [patch,hx,show E ≠ p by omega,empty]
      · simp [t₂,t₁,patch,hx]
    rwa [eq] at z
  have z := ((((((a.comp b).comp c).comp d).comp e).comp g).comp j)
  rw [show 1+(E-1-p).toNat+1+(f-(p+1)).toNat+1+(E-(f+1)).toNat+1 =
      1+(2*(E-p)).toNat by omega] at z
  exact z


def color (a : Nat) : Nat :=
  if a=1 then 2 else if a=2 then 1 else if a=3 then 3 else
  if a=6 then 7 else if a=5 then 4 else if a=27 then 8 else if a=31 ∨ a=17 then 6 else a
def paint (t : Int→Nat) : Int→Nat := fun x => color (t x)
theorem paintPatch (t : Int→Nat) (h : Int) (a : Nat) :
    paint (patch t h a)=patch (paint t) h (color a) := by
  funext x
  by_cases hx:x=h <;> simp [paint,patch,hx]

end Z2Split20Stock
#print axioms Z2Split20Stock.burnSafe
#print axioms Z2Split20Stock.redeemSafe
