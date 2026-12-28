import LaverEmbeddingPeriods.OrbitClosure
import LaverEmbeddingPeriods.CanonicalCopy

/-! Endgame from well-founded trace algebra and critical-value action.
The witnesses prior to this interface are not constructed here. -/
set_option autoImplicit false
open LaverTools.FiniteLD
open LaverTools.FiniteLD.Doubling
open LaverCopy.Canonical

namespace LaverCopy.Trace

universe u v w
variable {X : Type u} {Y : Type v} {mul : X → X → X} {j I : X}
  {rel : Y → Y → Prop} {C : X → Y} {cap : Y} {J : Y → Y}
  {n l : Nat}

/-- The order data and product's clipped critical-value law for one
fixed left realization. Only tests on nonidentity right traces occur. -/
def Represents (mul : X → X → X) (I : X) (rel : Y → Y → Prop)
    (C : X → Y) (cap : Y) (x : X) (F : Y → Y) : Prop :=
  (∀ y z, y ≠ I → z ≠ I → (rel (F (C y)) (F (C z)) ↔ rel (C y) (C z))) ∧
  ∀ y, y ≠ I →
    (rel cap (F (C y)) ∧ C (mul x y) = cap) ∨
    (¬rel cap (F (C y)) ∧ C (mul x y) = F (C y))

theorem Represents.cut {x : X} {F : Y → Y} (H : Represents mul I rel C cap x F)
    (identity : ∀ y, C y = cap ↔ y = I) (refl : rel cap cap)
    (y : X) (ne : y ≠ I) :
    mul x y = I ↔ rel cap (F (C y)) := by
  rw [←identity]
  rcases H.2 y ne with ⟨ge,eq⟩ | ⟨lt,eq⟩
  · exact ⟨fun _ => ge,fun _ => eq⟩
  · constructor
    · intro ct; rw [eq] at ct
      exact False.elim (lt (ct.symm ▸ refl))
    · exact fun ge => False.elim (lt ge)

theorem Represents.follow {f : Row n → X} (H : Represents mul I rel C cap j J)
    (identity : ∀ y, C y = cap ↔ y = I) (refl : rel cap cap)
    (head : f (gen n) = j)
    (hom : ∀ a b, f (canonical n a b) = mul (f a) (f b))
    (a : Nat → Y) (start : C j = a 0) (advance : ∀ i, i < l → J (a i)=a (i+1))
    (live : ∀ i, i ≤ l → ¬rel cap (a i)) :
    ∀ i, i ≤ l → C (f (rightPower n i))=a i ∧ f (rightPower n i) ≠ I := by
  intro i
  induction i with
  | zero =>
    intro _
    change C (f (gen n))=a 0 ∧ f (gen n) ≠ I
    rw [head]
    refine ⟨start, ?_⟩
    intro eq
    have ct : a 0=cap := start.symm.trans ((identity _).mpr eq)
    exact live _ (Nat.zero_le _) (ct.symm ▸ refl)
  | succ i ih =>
    intro le
    obtain ⟨ei,ne⟩ := ih (Nat.le_of_succ_le le)
    change C (f (canonical n (gen n) (rightPower n i))) = a (i+1) ∧
      f (canonical n (gen n) (rightPower n i)) ≠ I
    rw [hom,head]
    have step : J (C (f (rightPower n i)))=a (i+1) := by rw [ei,advance _ le]
    have lt : ¬ rel cap (J (C (f (rightPower n i)))) := by rw [step]; exact live _ le
    rcases H.2 _ ne with ⟨ge,_⟩ | ⟨_,eq⟩
    · exact False.elim (lt ge)
    · exact ⟨eq.trans step,fun e => lt ((H.cut identity refl _ ne).mp e)⟩


/-- Assemble closed trace data into the finite ranked conclusion. No height
bound, first-return index, finite embedding, or canonical comparison is
assumed. One left realization is selected per row of the now finite table,
and the distinguished one is selected at the generator. -/
theorem finiteTrace {Z : Type w} (r : Z → Z → Prop) (wf : WellFounded r)
    (height : X → Z) (drop : ∀ x, x ≠ I → r (height (mul x j)) (height x))
    (ident : ∀ x, mul I x = x)
    (ld : ∀ x y z, mul x (mul y z) = mul (mul x y) (mul x z))
    (trans : ∀ a b d, rel a b → rel b d → rel a d)
    (refl : rel cap cap) (identity : ∀ y, C y = cap ↔ y = I)
    (real : ∀ x, x ≠ j → ∃ F, Represents mul I rel C cap x F)
    (H : Represents mul I rel C cap j J)
    (l : Nat) (a : Nat → Y) (start : C j = a 0)
    (advance : ∀ i, i ≤ l → J (a i)=a (i+1))
    (live : ∀ i, i ≤ l → ¬rel cap (a i)) (last : a (l+1)=cap) :
    ∃ n, 1 ≤ n ∧ 2^g l ≤ (firstPhase n).period := by
  obtain ⟨n,f,inj,head,endpt,hom⟩ := classify (InvImage r height)
    (InvImage.wf height wf) drop ident ld
  have proper : ∀ x : Row n, x ≠ top (canonicalRank n) → f x ≠ I :=
    fun x hx e => hx (inj (e.trans endpt.symm))
  obtain ⟨atLast,ne⟩ := H.follow identity refl head hom a start
    (fun i hi => advance i (Nat.le_of_lt hi)) live l (Nat.le_refl _)
  have ok : rightPower n l ≠ top (canonicalRank n) :=
    fun e => ne ((congrArg f e).trans endpt)
  have pos : 1 ≤ n := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _))
      ((critical_proper _).mpr ok)
  have pick : ∀ x : Row n, ∃ F, Represents mul I rel C cap (f x) F ∧
      (f x = j → F=J) := by
    intro x
    by_cases eq : f x=j
    · rw [eq]; exact ⟨J,H,fun _ => rfl⟩
    · obtain ⟨F,h⟩ := real _ eq
      exact ⟨F,h,fun e => False.elim (eq e)⟩
  let F : Row n → Y → Y := fun x => Classical.choose (pick x)
  have spec (x : Row n) : Represents mul I rel C cap (f x) (F x) ∧
      (f x = j → F x=J) := Classical.choose_spec (pick x)
  refine ⟨n,pos,ranked n l rel trans (fun x => C (f x)) F cap ?_ ?_ refl ok ?_⟩
  · intro x y z hy hz
    exact (spec x).1.1 _ _ (proper y hy) (proper z hz)
  · intro x y hy
    have eq : canonical n x y = top (canonicalRank n) ↔
        mul (f x) (f y) = I := by
      rw [←hom,←endpt]
      exact ⟨congrArg f,fun e => inj e⟩
    exact eq.trans ((spec x).1.cut identity refl _ (proper y hy))
  · rw [(spec (gen n)).2 head, atLast, advance _ (Nat.le_refl _), last]

#check finiteTrace
#print axioms finiteTrace

/-- One more trace depth gives at least one extra exponential in the
proved exponent. All bounds are symbolic. -/
theorem D_step (i t : Nat) : D i t + 1 ≤ D i (t+1) := by
  induction i generalizing t with
  | zero =>
    change D 0 t + 1 ≤ D 0 t + 2^D 0 t
    exact Nat.add_le_add_left Nat.one_le_two_pow _
  | succ i ih =>
    change D (i+1) t + 1 ≤ D (i+1) t + D i (2^D (i+1) t)
    apply Nat.add_le_add_left
    let k := 2^D (i+1) t
    have hk : 0 < k := Nat.two_pow_pos _
    have eq : k = k - 1 + 1 := (Nat.sub_add_cancel hk).symm
    have h := ih (k-1)
    change 1 ≤ D i k
    rw [eq]; omega

theorem G_jump (i : Nat) {a b : Nat} (lt : a < b) : 2^G i a ≤ G i b := by
  have advance (k : Nat) {p q : Nat} (pq : p < q) : D k p < D k q := by
    induction q with
    | zero => omega
    | succ q ih =>
      have step := D_step k q
      by_cases eq : p=q
      · subst p; exact step
      · have small := ih (by omega); omega
  induction i generalizing a b with
  | zero =>
    have hb : D 0 (a+1) ≤ D 0 b := by
      rcases Nat.eq_or_lt_of_le (show a+1≤b from lt) with eq|hi
      · rw [eq]; exact Nat.le_refl _
      · exact Nat.le_of_lt (advance 0 hi)
    have h : 2^D 0 a ≤ D 0 b :=
      Nat.le_trans (Nat.le_add_left _ (D 0 a)) hb
    change 2^(2^(2^D 0 a)) ≤ 2^(2^D 0 b)
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)
  | succ i ih =>
    rw [G,G]
    exact ih (twoStrict (advance (i+1) lt))

theorem g_jump (l : Nat) : 2^g l ≤ g (l+1) := by
  match l with
  | 0 => exact Nat.le_refl _
  | 1 => exact Nat.le_refl _
  | 2 => exact Nat.le_refl _
  | i+3 =>
    have one : D (i+1) 1 = 1 := by
      have aux (k : Nat) : D k 1 = 1 := by
        induction k with
        | zero => rfl
        | succ k ih =>
          change 0 + D k 1 = 1
          rw [ih]
      exact aux _
    change 2^G i 1 ≤ G i (2^D (i+1) 1)
    rw [one]
    exact G_jump i (by decide)

theorem g_lower (l : Nat) : l ≤ g l := by
  induction l with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    exact Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_trans Nat.lt_two_pow_self (g_jump l))

theorem recoverPeriod {l : Nat} (h : ∃ n, 1 ≤ n ∧ 2^g l ≤ (firstPhase n).period) :
    ∃ n, 1 ≤ n ∧ 2^l ≤ (firstPhase n).period := by
  obtain ⟨n,pos,b⟩ := h
  exact ⟨n,pos,Nat.le_trans (Nat.pow_le_pow_right (by decide) (g_lower l)) b⟩

#check g_jump
#print axioms g_jump
#print axioms recoverPeriod

end LaverCopy.Trace
