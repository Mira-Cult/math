import Stair13.Encoding

namespace Stair13
open TMLib.Generic
open Geometry (LR)
set_option autoImplicit false

abbrev nearLeft (c : SplitConfig) : Fin 6 := c.tape (c.head-1)
abbrev nearRight (c : SplitConfig) : Fin 6 := c.tape (c.head+1)
abbrev center (c : SplitConfig) : Fin 6 := c.tape c.head

def role (c : SplitConfig) : Fin 7 := c.state.getD 0

def flightLength (c : SplitConfig) : Nat :=
  (pickFlight (role c) (center c) (nearLeft c) (nearRight c)).getD 1

theorem localRefinement (c : SplitConfig) (hc : Covered c) :
    1 ≤ flightLength c ∧ flightLength c ≤ 4 ∧
    native.advance (flightLength c) (encode (role c) c) =
      encode (role (split.step c).1) (split.step c).1 ∧
    ∀ i, i < flightLength c →
      ((native.step (native.advance i (encode (role c) c))).2.beep = true ↔
        i = 0 ∧ (split.step c).2.beep = true) := by
  obtain ⟨⟨q,hq,hr⟩,_⟩ := hc
  let r := rightWord c.tape c.head
  have hh : r ∈ words q (center c) (nearLeft c) := hr
  obtain ⟨a,s,ha,hs,_hpa,checks⟩ := splitAdmitted hh
  obtain ⟨n,find,lo,hi,ok⟩ := selectedFlight hh ha hs
  have hrq : role c = q := by simp [role,hq]
  have len : flightLength c = n := by
    unfold flightLength
    rw [hrq]
    change (pickFlight q (center c) (nearLeft c) r.a).getD 1 = n
    simp [find]
  have ss : split.step c = (newSplit c a s,.executed a.marked false) := by
    simp [split,Machine.step,hq,ha,hs,newSplit]
  have hob : leftBookSide s = decide (a.move = .left) :=
    of_decide_eq_true ((Bool.and_eq_true_iff.mp checks).1)
  have trace := goodFlight_exact ok
  change plateRun n (inputPlate q (center c) (nearLeft c) (nearRight c)) =
    some (outputPlate a s (nearLeft c) (nearRight c),
      a.marked :: List.replicate (n-1) false) at trace
  obtain ⟨fixed,untouched,marks⟩ := plateRun_real (fitsInput q c) trace
  have final := fitsOutput c a hob
  have agree : Outside (base c.head) (native.advance n (encode q c))
      (encode s (newSplit c a s)) := by
    intro x hx
    exact (encodedOutside q s c a x hx).trans (untouched x hx).symm
  have eq := fits_unique fixed final agree
  rw [len,hrq,ss]
  refine ⟨lo,hi,eq,?_⟩
  intro i ih
  rw [marks i ih]
  cases i with
  | zero => simp [Tick.beep]
  | succ j => simp [Tick.beep,show j < n-1 by omega]

private theorem advanceAdd {n k : Nat} {C D : Type} [DecidableEq C]
    (M : Machine n k C D) (m t : Nat) (c : Config n k C) :
    M.advance (m+t) c = M.advance t (M.advance m c) := by
  induction m generalizing c with
  | zero => simp [Machine.advance]
  | succ m ih => simpa [Nat.succ_add,Machine.advance] using ih (M.step c).1

theorem encodedBlank : encode 0 split.initial = native.initial := by
  have bp : ∀ (s : Bool) (i : Fin 2), book s 0 i = 0 := by decide
  change (⟨some (embedRole 0),2*(0:Int)-1+port 0,
    encodedTape 0 0 (fun _ => 0)⟩ : NativeConfig) = ⟨some 0,0,fun _ => 0⟩
  have f : encodedTape 0 0 (fun _ => 0) = fun _ => 0 := by
    funext x
    exact bp _ _
  rw [f]
  rfl

def mu : Nat → Nat
  | 0 => 0
  | k+1 => mu k + flightLength (split.run k)

theorem muStep (n : Nat) : mu n + 1 ≤ mu (n+1) ∧ mu (n+1) ≤ mu n + 4 := by
  have x := localRefinement _ (splitCovered n)
  change mu n + 1 ≤ mu n + flightLength (split.run n) ∧
       mu n + flightLength (split.run n) ≤ mu n + 4
  omega

theorem muMono {n m : Nat} (le : n ≤ m) : mu n ≤ mu m := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    change mu n ≤ mu (m+1)
    have hh := (muStep m).1
    omega

theorem muGe (n : Nat) : n ≤ mu n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => have hh := (muStep n).1; omega

theorem muDiff (s k : Nat) : mu (s+k) ≤ mu s + 4*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have v := (muStep (s+k)).2
    change mu (s+k+1) ≤ mu s+4*(k+1)
    omega

theorem covers (t : Nat) : ∃ n, mu n ≤ t ∧ t < mu (n+1) := by
  induction t with
  | zero =>
    refine ⟨0,by decide,?_⟩
    have h := (muStep 0).1
    change 0+1 ≤ mu 1 at h
    change 0 < mu 1
    omega
  | succ t ih =>
    obtain ⟨n,h,hh⟩ := ih
    by_cases x : t + 1 < mu (n+1)
    · exact ⟨n, by omega, x⟩
    · have p := (muStep (n+1)).1
      exact ⟨n+1, by omega, by omega⟩

theorem nativeAt (n : Nat) :
    native.run (mu n) = encode (role (split.run n)) (split.run n) := by
  induction n with
  | zero => exact encodedBlank.symm
  | succ n ih =>
    change native.advance (mu n+flightLength (split.run n)) native.initial = _
    rw [advanceAdd]
    change native.advance (flightLength (split.run n)) (native.run (mu n)) = _
    rw [ih,splitRunNext]
    exact (localRefinement _ (splitCovered n)).2.2.1

theorem exactInterval (n i : Nat) (hi : i < flightLength (split.run n)) :
    (native.step (native.run (mu n+i))).2.beep = true ↔
      i = 0 ∧ (split.step (split.run n)).2.beep = true := by
  change (native.step (native.advance (mu n+i) native.initial)).2.beep = true ↔ _
  rw [advanceAdd]
  change (native.step (native.advance i (native.run (mu n)))).2.beep = true ↔ _
  rw [nativeAt]
  exact (localRefinement _ (splitCovered n)).2.2.2 i hi

theorem clockQuiet {lo hi : Nat} (h : ∀ n, lo ≤ n → n < hi →
    (split.step (split.run n)).2.beep ≠ true) :
    ∀ t, mu lo ≤ t → t < mu hi → (native.step (native.run t)).2.beep ≠ true := by
  intro t ht hh ht0
  obtain ⟨n,u,v⟩ := covers t
  have h0 : lo ≤ n := by
    by_cases e : lo ≤ n
    · exact e
    · have z := muMono (show n+1 ≤ lo by omega)
      omega
  have h1 : n < hi := by
    by_cases e : n < hi
    · exact e
    · have z := muMono (show hi ≤ n by omega)
      omega
  have time : t=mu n+(t-mu n) := by omega
  have b : t-mu n < flightLength (split.run n) := by
    change t < mu n+flightLength (split.run n) at v
    omega
  rw [time] at ht0
  exact h n h0 h1 ((exactInterval n _ b).1 ht0).2

end Stair13
