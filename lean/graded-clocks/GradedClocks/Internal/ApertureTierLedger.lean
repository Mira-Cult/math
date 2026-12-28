import GradedClocks.Internal.ApertureTierSpan

/-! A comparison on the original typing. Width is a maximum, not a
sum over the source. Only a positive application retained in a
specialization can open a lower-grade hereditary request. -/
namespace Aperture.Tier.Native.Ask
open Pure.Oracle (E)
open Scan (ht)
open Meter (fee extra)
variable {Γ : List Ty} {t : E} {a : Ty} {g m H B : Nat}

def requests : {Γ : List Ty} → {t : E} → {a : Ty} → Check g Γ t a → Nat
  | _, _, _, .lam t | _, _, _, .gen _ t => requests t
  | _, _, _, .spec (j := j) _ _ _ t => max j (requests t)
  | _, _, _, .bind p q => max (requests p) (requests q)
  | _, _, _, _ => 0

def ledger (f : Nat → Ty → Ty → Nat) : {Γ : List Ty} → {t : E} → {a : Ty} → Check g Γ t a → Nat
  | _, _, a, .ret _ => ht a
  | _, _, _, .lam (a := a) (b := b) d => max (ht (.arr a b)) (ledger f d)
  | _, _, b, .call (a := a) _ _ => ht (.arr a b)
  | _, _, b, .bind (a := a) p q => max (max (ht a) (ht b)) (max (ledger f p) (ledger f q))
  | _, _, a, .recN _ _ _ => ht a
  | _, _, _, .gen (j := j) (a := a) _ d => max (ht (.all j a)) (ledger f d)
  | _, _, _, .spec (j := j) (a := b) x _ _ d => max (f j x b) (ledger f d)
  | _, _, _, .zero | _, _, _, .succ _ => 0

def header (d : Check g Γ t a) := ledger (fun _ x b => max (ht x) (ht b)) d
def marked (d : Check g Γ t a) := ledger (fun j x b => Scan.cost j 0 x b) d
def live (d : Check g Γ t a) := ledger (fun j x b => Scan.scan j 0 x b) d

theorem requested (d : Check g Γ t a) (r) : charge true d r = requests d := by
  induction d generalizing r <;> cases r <;>
    simp_all [charge,requests,expose,fee,extra]

theorem usedLe (d : Check g Γ t a) : requests d ≤ g := by
  induction d <;> simp_all [requests,Nat.max_le]

theorem convert (d : Check g Γ t a) (u : requests d ≤ m)
    {f k : Nat → Ty → Ty → Nat} (h : ledger f d ≤ H) (b : H ≤ B)
    (incl : ∀ j x y, j ≤ m → f j x y ≤ H → k j x y ≤ B) :
    ledger k d ≤ B := by
  induction d with
  | zero | succ => exact Nat.zero_le _
  | call | ret | recN => exact Nat.le_trans h b
  | lam _ ih | gen _ _ ih =>
    rw [ledger] at h ⊢
    exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.max_le.mp h).1 b,ih u (Nat.max_le.mp h).2⟩
  | bind p q ih ip =>
    rw [requests] at u
    rw [ledger] at h ⊢
    obtain ⟨f,l⟩ := Nat.max_le.mp h
    exact Nat.max_le.mpr ⟨Nat.le_trans f b,
      Nat.max_le.mpr ⟨ih (Nat.max_le.mp u).1 (Nat.max_le.mp l).1,
        ip (Nat.max_le.mp u).2 (Nat.max_le.mp l).2⟩⟩
  | spec x h1 y d ih =>
    rw [requests] at u
    rw [ledger] at h ⊢
    exact Nat.max_le.mpr ⟨incl _ _ _ (Nat.max_le.mp u).1 (Nat.max_le.mp h).1,
      ih (Nat.max_le.mp u).2 (Nat.max_le.mp h).2⟩

theorem tower (d : Check g Γ t a) (u : requests d ≤ m) (h : header d ≤ H) :
    live d ≤ Scan.Tower.budget m H := by
  have base : 2 * H ≤ Scan.Tower.budget m H := Scan.Tower.base
  apply convert d u h (by omega)
  intro j x b e input
  exact Scan.Tower.scan_bound (Nat.max_le.mp input).1 (Nat.max_le.mp input).2 e

theorem small (d : Check g Γ t a) (u : requests d ≤ 2) (h : marked d ≤ H) :
    live d ≤ 2 * H := by
  apply convert d u h (by omega)
  intro j x b e input
  rw [Scan.cost] at input
  exact Scan.Small.two e (Nat.max_le.mp input).1 (Nat.max_le.mp (Nat.max_le.mp input).2).1
    (Nat.max_le.mp (Nat.max_le.mp input).2).2

theorem proper (d : Check g Γ t a) (u : requests d ≤ 0) :
    live d = marked d := by
  apply Nat.le_antisymm
  · apply convert d u (Nat.le_refl (marked d)) (Nat.le_refl _)
    intro j x b e input
    have eq := Nat.eq_zero_of_le_zero e
    subst j
    rw [Scan.cost] at input
    exact Scan.Small.zero (Nat.max_le.mp input).1 (Nat.max_le.mp (Nat.max_le.mp input).2).2
  · apply convert d u (Nat.le_refl (live d)) (Nat.le_refl _)
    intro j x b e input
    have r := Scan.Req.bounds (j := j) (c := 0) (a := x) (u := b) input
    exact Nat.max_le.mpr ⟨r.1,Nat.max_le.mpr r.2⟩

def Window (p q : Nat) := p ≤ q ∧ q ≤ 8*p+35
theorem Window.join {p q r s} (l : Window p q) (v : Window r s) :
    Window (max p r) (max q s) := by unfold Window at *; omega

theorem Span.window {p q} (x : Span p q) : Window p q := by unfold Span Window at *; omega

theorem Window.wrap {p q} (w : Window p q) (u : height a ≤ 8*p+15) (r : Bool) :
    Window p (expose false r a q) := by
  cases r
  · change Window p (max (max (height a) 15 + 8) q)
    unfold Window at *; omega
  · exact w

theorem typedWindow (d : Check g Γ t a) (r : Bool) :
    Window (live d) (charge false d r) := by
  unfold live
  induction d generalizing r with
  | @ret Γ i a e =>
    rw [ledger,charge]
    exact (side a).window.wrap (side a).2 _
  | @lam Γ t a b d ih =>
    rw [ledger,charge]
    have z : Span (ht (.arr a b)) (height (.arr a b)) := side _
    exact (z.window.join (ih false)).wrap (by unfold Span at z; omega) _
  | zero =>
    rw [ledger,charge]
    exact (show Window 0 7 from ⟨by decide,by decide⟩).wrap (by decide) _
  | succ =>
    rw [ledger,charge]
    exact ⟨Nat.zero_le _,by decide⟩
  | @call Γ i j a b f x =>
    rw [ledger,charge]
    exact (side (.arr a b)).window
  | @bind Γ t q a b p u l k =>
    rw [ledger,charge]
    apply Window.join _ (l false |>.join (k false))
    have ha : Span (ht a) (height a) := side _
    have hb : Span (ht b) (height b) := side _
    change Window _ (max (height a + 6) (max (height b) 15 + 12))
    unfold Window Span at *; omega
  | @recN Γ i j k a z f n =>
    rw [ledger,charge]
    have h : Span (ht a) (height a) := side _
    change Window _ (max (height a) 15 + 20)
    unfold Window Span at *; omega
  | @gen Γ j t a v d ih =>
    rw [ledger,charge]
    have z : Span (ht (.all j a)) (height (.all j a)) := side _
    exact (z.window.join (ih true)).wrap (by unfold Span at z; omega) _
  | @spec Γ t j a x h v d ih =>
    rw [ledger,charge]
    have z := scanSpan j 0 x a
    apply (z.window.join (ih true)).wrap
    have r := (Scan.Req.bounds (j := j) (c := 0) (a := enc x) (u := enc a)
      (Nat.le_refl _)).2.2
    rw [← encInst] at r
    change ht (enc (inst j 0 x a)) ≤ _
    unfold Span at z; omega

end Aperture.Tier.Native.Ask
