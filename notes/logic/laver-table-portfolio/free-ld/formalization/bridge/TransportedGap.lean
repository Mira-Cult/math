import Std

namespace LaverGap

/-- Abstract good-element algebra; all fields are hypotheses, not axioms
    asserting that the Laver inverse limit supplies an instance. -/
structure GoodAlgebra (E : Type) where
  app : E → E → E
  comp : E → E → E
  one : E
  J : E → Nat → Nat
  cr : E → Nat
  tr : Nat → E → E → Prop
  mono : ∀ a x y, x ≤ y → J a x ≤ J a y
  strictMono : ∀ a x y, x < y → J a x < J a y
  fixes : ∀ a, a ≠ one → ∀ x, x < cr a → J a x = x
  moves : ∀ a, a ≠ one → ∀ x, cr a ≤ x → x < J a x
  critical_app : ∀ a b, b ≠ one → app a b ≠ one ∧ cr (app a b) = J a (cr b)
  app_action : ∀ a b x, J (app a b) (J a x) = J a (J b x)
  comp_action : ∀ a b x, J (comp a b) x = J a (J b x)
  braid : ∀ a b, comp a b = comp (app a b) a
  comp_app : ∀ a b x, app (comp a b) x = app a (app b x)
  ld : ∀ a b c, app a (app b c) = app (app a b) (app a c)
  one_app : ∀ a, app one a = a
  tr_refl : ∀ r a, tr r a a
  tr_symm : ∀ r a b, tr r a b → tr r b a
  tr_trans : ∀ r a b c, tr r a b → tr r b c → tr r a c
  tr_down : ∀ r s a b, s ≤ r → tr r a b → tr s a b
  tr_app : ∀ r a b c d, tr r a b → tr r c d → tr r (app a c) (app b d)
  tr_high : ∀ a, a ≠ one → ∀ r, r ≤ cr a → tr r a one
  tr_transport : ∀ r a b c, tr r b c → tr (J a r) (app a b) (app a c)
  tr_action : ∀ r a b x, tr r a b → x < r → J a x < r → J a x = J b x

namespace GoodAlgebra

variable {E : Type} (S : GoodAlgebra E)

def Avoid (a : E) (δ μ : Nat) : Prop :=
  ∀ x, S.J a x < δ ∨ μ ≤ S.J a x

def CriticalBelow (a : E) (δ : Nat) : Prop :=
  a ≠ S.one ∧ S.cr a < δ

def prefixes : E → List E → List E
  | a, [] => [a]
  | a, x :: xs => a :: prefixes (S.app a x) xs

theorem critical_gap (a : E) (ha : a ≠ S.one) :
    S.Avoid a (S.cr a) (S.J a (S.cr a)) := by
  intro x
  by_cases hx : x < S.cr a
  · left
    rwa [S.fixes a ha x hx]
  · right
    exact S.mono a _ _ (Nat.le_of_not_gt hx)

private theorem alternate_identity (l t x : E) :
    S.app (S.comp l (S.app l t)) (S.app l x) =
      S.app l (S.app (S.comp l t) x) := by
  rw [S.comp_app, S.comp_app]
  rw [← S.ld]

private theorem transported_small (l t : E) (ht : t ≠ S.one) (x : E)
    (β : Nat) (hβ : β < S.J l (S.cr t)) :
    S.tr (S.J l β) (S.app (S.comp l (S.app l t)) x) (S.app l x) := by
  have hc := S.critical_app l t ht
  have htr : S.tr β (S.app (S.app l t) x) x := by
    have h := S.tr_app β (S.app l t) S.one x x
      (S.tr_high _ hc.1 β (by rw [hc.2]; exact Nat.le_of_lt hβ))
      (S.tr_refl β x)
    simpa only [S.one_app] using h
  rw [S.comp_app]
  exact S.tr_transport β l _ _ htr

private theorem invariant_gap (l t a v : E) (ht : t ≠ S.one)
    (hδ : 0 < S.J l (S.cr t))
    (ha : S.CriticalBelow a (S.J l (S.cr t)))
    (hinv : S.tr (S.J l (S.J l (S.J t (S.cr t)))) (S.app l a)
      (S.app (S.comp l (S.app l t)) v)) :
    S.Avoid a (S.J l (S.cr t)) (S.J l (S.J t (S.cr t))) := by
  let δ := S.J l (S.cr t)
  let μ := S.J l (S.J t (S.cr t))
  let H := S.comp l (S.app l t)
  have hc := S.critical_app l t ht
  have hH : S.Avoid H (S.J l δ) (S.J l μ) := by
    intro x
    have h := S.critical_gap (S.app l t) hc.1 x
    rw [hc.2, S.app_action] at h
    dsimp only [H]
    rw [S.comp_action]
    exact h.elim (fun h => Or.inl (S.strictMono l _ _ h))
      (fun h => Or.inr (S.mono l _ _ h))
  have low : ∀ α, α < δ → S.J a α < δ ∨ μ ≤ S.J a α := by
    intro α hα
    by_cases hd : S.J a α < δ
    · exact Or.inl hd
    · right
      have hlo : δ ≤ S.J a α := by omega
      by_cases hhi : S.J a α < μ
      · exfalso
        have hμ : δ < μ := S.strictMono l _ _ (S.moves t ht _ (Nat.le_refl _))
        have hinput : S.J l α < S.J l μ :=
          S.strictMono l _ _ (Nat.lt_trans hα hμ)
        have hout : S.J (S.app l a) (S.J l α) < S.J l μ := by
          rw [S.app_action]
          exact S.strictMono l _ _ hhi
        have heq := S.tr_action _ _ _ _ hinv hinput hout
        have hHa : S.J H α = S.J l α := by
          dsimp only [H]
          rw [S.comp_action, S.fixes _ hc.1 α (by rw [hc.2]; exact hα)]
        change S.J (S.app l a) (S.J l α) = S.J (S.app H v) (S.J l α) at heq
        have eq2 : S.J l (S.J a α) = S.J H (S.J v α) := by
          calc
            _ = S.J (S.app l a) (S.J l α) := (S.app_action l a α).symm
            _ = S.J (S.app H v) (S.J l α) := heq
            _ = S.J (S.app H v) (S.J H α) := by rw [hHa]
            _ = _ := S.app_action H v α
        have bad := hH (S.J v α)
        have hlow := S.mono l _ _ hlo
        have hhigh := S.strictMono l _ _ hhi
        rw [← eq2] at bad
        omega
      · omega
  intro α
  by_cases hα : α < δ
  · exact low α hα
  · have hb : δ - 1 < δ := by omega
    have hcβ : S.cr a ≤ δ - 1 := by
      have := ha.2
      change S.cr a < δ at this
      omega
    have hmove := S.moves a ha.1 _ hcβ
    have hl := low (δ - 1) hb
    have hμβ : μ ≤ S.J a (δ - 1) := by omega
    right
    exact Nat.le_trans hμβ (S.mono a _ _ (by omega))

private theorem invariant_step (l t a v x : E) (ht : t ≠ S.one)
    (hδ : 0 < S.J l (S.cr t))
    (ha : S.CriticalBelow a (S.J l (S.cr t)))
    (hinv : S.tr (S.J l (S.J l (S.J t (S.cr t)))) (S.app l a)
      (S.app (S.comp l (S.app l t)) v)) :
    S.tr (S.J l (S.J l (S.J t (S.cr t)))) (S.app l (S.app a x))
      (S.app (S.comp l (S.app l t)) (S.app v x)) := by
  let δ := S.J l (S.cr t)
  let μ := S.J l (S.J t (S.cr t))
  let H := S.comp l (S.app l t)
  let β := δ - 1
  have hb : β < δ := by omega
  have hcβ : S.cr a ≤ β := by
    have := ha.2
    change S.cr a < δ at this
    omega
  have hm := S.moves a ha.1 β hcβ
  have hg := S.invariant_gap l t a v ht hδ ha hinv β
  have hμ : μ ≤ S.J a β := by omega
  have hcut : S.J l μ ≤ S.J (S.app l a) (S.J l β) := by
    rw [S.app_action]
    exact S.mono l _ _ hμ
  have hsmall := S.transported_small l t ht x β hb
  have hright := S.tr_down _ _ _ _ hcut
    (S.tr_transport (S.J l β) (S.app l a) _ _ (S.tr_symm _ _ _ hsmall))
  have hleft := S.tr_app (S.J l μ) _ _ (S.app H x) (S.app H x) hinv
    (S.tr_refl _ _)
  rw [S.ld l a x, S.ld H v x]
  exact S.tr_trans _ _ _ _ hright hleft

private theorem invariant_path (l t : E) (ht : t ≠ S.one)
    (hδ : 0 < S.J l (S.cr t)) :
    ∀ (xs : List E) (a v : E),
    (∀ y ∈ S.prefixes a xs, S.CriticalBelow y (S.J l (S.cr t))) →
    S.tr (S.J l (S.J l (S.J t (S.cr t)))) (S.app l a)
      (S.app (S.comp l (S.app l t)) v) →
    ∀ y ∈ S.prefixes a xs, S.Avoid y (S.J l (S.cr t)) (S.J l (S.J t (S.cr t))) := by
  intro xs
  induction xs with
  | nil =>
    intro a v hp hi y hy
    simp [prefixes] at hy
    subst y
    exact S.invariant_gap l t a v ht hδ (hp a (by simp [prefixes])) hi
  | cons x xs ih =>
    intro a v hp hi y hy
    have ha := hp a (by simp [prefixes])
    simp only [prefixes, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact S.invariant_gap l t y v ht hδ ha hi
    · apply ih (S.app a x) (S.app v x) ?_ (S.invariant_step l t a v x ht hδ ha hi) y hy
      intro z hz
      exact hp z (by simp only [prefixes, List.mem_cons]; exact Or.inr hz)

/-- Every prefix (including the empty path) avoids the gap [δ, μ).
    All elements in E are assumed good; prefix critical ranks are defined
    only under the explicit nonidentity hypotheses. -/
theorem alternate_copy_gap (l t : E) (ht : t ≠ S.one)
    (hδ : 0 < S.J l (S.cr t)) (xs : List E)
    (hp : ∀ y ∈ S.prefixes (S.comp l t) xs, S.CriticalBelow y (S.J l (S.cr t))) :
    ∀ y ∈ S.prefixes (S.comp l t) xs, S.Avoid y (S.J l (S.cr t)) (S.J l (S.J t (S.cr t))) := by
  have hc := S.critical_app l t ht
  have hbase : S.Avoid (S.comp l t) (S.J l (S.cr t)) (S.J l (S.J t (S.cr t))) := by
    intro α
    rw [S.braid, S.comp_action]
    have h := S.critical_gap (S.app l t) hc.1 (S.J l α)
    rwa [hc.2, S.app_action l t (S.cr t)] at h
  cases xs with
  | nil =>
    intro y hy
    simp [prefixes] at hy
    rwa [hy]
  | cons x xs =>
    intro y hy
    simp only [prefixes, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hbase
    · have hi : S.tr (S.J l (S.J l (S.J t (S.cr t))))
          (S.app l (S.app (S.comp l t) x))
          (S.app (S.comp l (S.app l t)) (S.app l x)) := by
        rw [S.alternate_identity]
        exact S.tr_refl _ _
      apply S.invariant_path l t ht hδ xs (S.app (S.comp l t) x) (S.app l x) ?_ hi y hy
      intro z hz
      exact hp z (by simp only [prefixes, List.mem_cons]; exact Or.inr hz)

#print axioms alternate_copy_gap
end GoodAlgebra
end LaverGap
