import Stair28.TwoProtectorRestart
import Stair28.Iteration

namespace Stair28.TwoProtectorCut
open TMLib.Generic
open Geometry (LR)
open TwoProtectorReturn TwoProtectorRestart
set_option autoImplicit false

def encoding6 (h : Int) (w : List Nat) : C6 := atR 0 h [] (G::blocks (w++[0]))

/-- The target must deliver the actual old action, not an observationally
plausible output with a changed time or a false inner mark. -/
def Agreement (h : Int) (w : List Nat) : Prop :=
  let p := action w
  target.advance p.ticks (encoding6 h w) = encoding6 (h+p.shift) p.word ∧
  ∀ i < p.ticks,
    (target.step (target.advance i (encoding6 h w))).2.beep = true ↔ p.mark = some i

/-- Exactly the yet-unproved nonzero-word obligation. -/
def PositiveCuts : Prop :=
  ∀ (h : Int) (w : List Nat) (z c : Nat) (ds : List Nat),
    splitWord w = .inr (z,c,ds) → Agreement h w

theorem for_zero (h : Int) (w : List Nat) (z : Nat) (tag : splitWord w = .inl z) :
    Agreement h w := by
  have ez := split_zero w z tag
  subst w
  simp only [Agreement,action,tag]
  have he : encoding6 h (List.replicate z 0) = atR 0 h [] (G::run P (z+1)) := by
    simp only [encoding6,blocks_zero_pad,blocks,run_zero,List.nil_append]
    rw [run_snoc]
    rfl
  rw [he]
  have run := (restart6 h z).exec
  constructor
  · have first := run.1
    rw [restart_ticks] at first
    simpa only [show h-2=h+(-2) by omega,encoding6,blocks,List.singleton_append,
      run_zero,List.nil_append,List.cons_append,List.append_assoc] using first
  · intro t ht
    have b : t < (false :: (off (z+1) ++ [true] ++ off (3*z+9))).length :=
      (restart_ticks z).symm ▸ ht
    rw [run.2 t b]
    change (false :: (off (z+1) ++ [true] ++ off (3*z+9)))[t] = true ↔ _
    rw [restart_word_get]
    simp only [Option.some.injEq]
    omega

theorem every_cut (p : PositiveCuts) (h : Int) (w : List Nat) : Agreement h w := by
  cases eq : splitWord w with
  | inl z => exact for_zero h w z eq
  | inr data =>
    obtain ⟨z,c,ds⟩ := data
    exact p h w z c ds eq

private theorem advance_add6 (m n : Nat) (c : C6) :
    target.advance (m+n) c = target.advance n (target.advance m c) := by
  induction m generalizing c with
  | zero => simp [Machine.advance]
  | succ m ih => simpa [Nat.succ_add,Machine.advance] using ih ((target.step c).1)

theorem target_site (p : PositiveCuts) (k : Nat) :
    target.run (siteTime k) = encoding6 (sites k).head (siteWord k) := by
  induction k with
  | zero => exact cold_boundary
  | succ k ih =>
    have step := (every_cut p (sites k).head (siteWord k)).1
    change target.run (siteTime k + (action (siteWord k)).ticks) =
      encoding6 ((sites k).head + (action (siteWord k)).shift) (action (siteWord k)).word
    rw [Machine.run,advance_add6]
    change target.advance (action (siteWord k)).ticks (target.run (siteTime k)) = _
    rw [ih]
    exact step

theorem target_site_event (p : PositiveCuts) (k t : Nat) (ht : t < (action (siteWord k)).ticks) :
    target.eventSystem.BeepAt (siteTime k+t) ↔ (action (siteWord k)).mark = some t := by
  rw [target.eventSystem_beep,Machine.run,advance_add6]
  change (target.step (target.advance t (target.run (siteTime k)))).2.beep = true ↔ _
  rw [target_site p]
  exact (every_cut p (sites k).head (siteWord k)).2 t ht

/-- Complete *conditional* transfer: no missing interior clock and no
retiming. The only input is the explicitly remaining PositiveCuts
proof. This module does not provide that proof. -/
theorem exact_events_of_positive (p : PositiveCuts) (t : Nat) :
    target.eventSystem.BeepAt t ↔ machine.eventSystem.BeepAt t := by
  by_cases hc : t < 8
  · exact cold_events t hc
  · have ub : t < siteTime (t+1) := by have hh := site_time_ge (t+1); omega
    obtain ⟨j,_,first,last⟩ := site_index t t (by omega) ub
    let i := t-siteTime j
    have clock : t = siteTime j+i := by dsimp [i]; omega
    rw [site_step] at last
    have hi : i < (action (siteWord j)).ticks := by dsimp [i]; omega
    rw [clock,target_site_event p j i hi,site_event j i hi]


/-- Sliced constant-glyph scan on the paid chart, retaining the full
authored left word. The scanned width can be zero. -/
theorem rightRun (q : Q) (x y : Ink) (h : Int) (n : Nat) (l r : List Ink)
    (a : trans6 q (shade x) = arm (shade y) .right q) :
    Path6 (atR q h l (run x n++r)) (off n)
      (atR q (h+n) (run y n++l) r) := by
  induction n generalizing h l with
  | zero => simpa using Path6.done (atR q h l r)
  | succ n ih =>
    have rest := ih (h+1) (y::l)
    have step := Path6.then_R (m:=false) a rest
    have tail : run y n ++ y::l = run y (n+1)++l := by
      simpa only [List.append_assoc,List.singleton_append,run_succ] using
        congrArg (fun xs => xs++l) (run_snoc y n)
    rw [tail] at step
    simpa only [off_succ,run_succ,List.cons_append,
      show h+1+(n:Int)=h+((n+1:Nat):Int) by omega] using step

/-- After a positive contact (or a certified high promotion), reclaim
the exact unpainted X suffix and cross the real enclosing P into the
ordinary restore/search state. This is not the HIGH restoration loop. -/
theorem lender6 (h : Int) (n : Nat) (l r : List Ink) :
    Path6 (atR 2 h l (run X n++P::r)) (off (n+1))
      (atR 5 (h+n+1) (P::run O n++l) r) := by
  have scan := rightRun 2 X O h n l (P::r) rfl
  have cross : Path6 (atR 2 (h+n) (run O n++l) (P::r)) [false]
      (atR 5 (h+n+1) (P::run O n++l) r) :=
    Path6.then_R (q:=2) (q':=5) (x:=P) (w:=P) rfl (.done _)
  have hh : off n ++ [false] = off (n+1) := by rw [←off_sum]; rfl
  simpa only [hh] using scan.append cross

/-- The genuine positive entry: old and new consume exactly the same
z zeros and tested height, create an owned E, and reach the same
initial comparison cut. Every tick of the target prefix is silent. -/
theorem strip6 (h : Int) (z c : Nat) (r pad : List Ink) :
    Path6 (atR 0 h pad (G::run P z++run X (c+1)++P::r)) (off (z+c+3))
      (atR 5 (h+z+c+3) (P::run O c++E::(run B (z+1)++pad)) r) := by
  have bank := rightRun 1 P B (h+1) z (B::pad) (X::run X c++P::r) rfl
  have hs : run B z ++ B::pad = run B (z+1)++pad := by
    simpa only [List.append_assoc,List.singleton_append,run_succ] using
      congrArg (fun xs => xs++pad) (run_snoc B z)
  rw [hs] at bank
  have rest := lender6 (h+1+z+1) c (E::(run B (z+1)++pad)) r
  have hh : h+1+(z:Int)+1+c+1=h+z+c+3 := by omega
  rw [hh] at rest
  have carve := Path6.then_R (q:=1) (q':=2) (w:=E) (x:=X) (m:=false) rfl rest
  have done := Path6.then_R (q:=0) (q':=1) (w:=B) (x:=G) (m:=false) rfl (bank.append carve)
  simpa only [←off_succ,off_sum,show z+(c+1+1)+1=z+c+3 by omega,
    run_succ,List.append_assoc,List.cons_append] using done

end Stair28.TwoProtectorCut
