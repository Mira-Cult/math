import Stair28.UnaryBattlePositive
import Stair28.Budget

namespace Stair28.UnaryBattleTermination
open TMLib.Generic
open Stair28.UnaryBattleReturn Stair28.UnaryBattleRestart Stair28.UnaryBattleCut
open Stair28.UnaryBattlePositive
open BeeperPA.Worm

theorem advance_add (c : C6) (a b : Nat) :
    target.advance (a+b) c = target.advance b (target.advance a c) := by
  induction b with
  | zero => rfl
  | succ b ih =>
      rw [Nat.add_succ, Machine.advance_succ_end, ih, Machine.advance_succ_end]

theorem real_halt_at_blank (h : Int) (l : List Ink) :
    (target.step (atR 1 h l [])).2 = .executed false true := by
  rw [blankAt]
  have hr : (Z.mk RESTORE h l [G]).cells h = G := by simp [Z.cells]
  simp [atR,view,target,Machine.step,hr,trans6,shade,G]

theorem zero_reaches_halt (h : Int) (z : Nat) :
    (target.step (target.advance (z+2) (encoding6 h (List.replicate z 0)))).2 =
      .executed false true := by
  have he : encoding6 h (List.replicate z 0) = atR 0 h [] (G::run P (z+1)) := by
    simp only [encoding6,blocks_zero_pad,blocks,run_zero,List.nil_append]
    simp only [run_snoc,run_succ]
  rw [he]
  have path := Path6.then_R (q:=0) (q':=1) (x:=G) (w:=B) (m:=false)
    rfl (collect6 (h+1) [B] (z+1))
  have hr := path.exec.1
  rw [List.length_cons,off_len] at hr
  rw [show z + 2 = (z + 1) + 1 by omega,hr]
  exact real_halt_at_blank _ _

def words (w : List Nat) : Nat → List Nat
  | 0 => w
  | i+1 => (action (words w i)).word

def cuts (h : Int) (w : List Nat) : Nat → Int
  | 0 => h
  | i+1 => cuts h w i + (action (words w i)).shift

def clocks (w : List Nat) : Nat → Nat
  | 0 => 0
  | i+1 => clocks w i + (action (words w i)).ticks

private theorem step_law (w : List Nat) (pos : isAllZero w.reverse = false) :
    let (Y,_z) := splitTrailingZeros w.reverse
    ∃ m p, (action w).word.reverse=cand Y m ++ List.replicate p 0 := by
  cases he : splitWord w with
  | inl z =>
    have h := (zero_site_semantics _).mpr ⟨z,he⟩
    simp [pos] at h
  | inr p =>
    obtain ⟨z,c,ds⟩ := p
    obtain ⟨hw,hs,act⟩ := action_cand w z c ds he
    rw [hw,splitTrailingZeros_stripped hs z]
    exact ⟨z+1,(BeeperPA.Worm.B (ds.reverse++[c+1])).sum,act⟩

private theorem replay_cuts (w : List Nat) (h : Int) (i : Nat)
    (pre : ∀ j < i, isAllZero (words w j).reverse = false) :
    target.advance (clocks w i) (encoding6 h w) = encoding6 (cuts h w i) (words w i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have pos := pre i (by omega)
    have past := ih (fun j hj => pre j (by omega))
    simp only [clocks,words,cuts,advance_add,past]
    cases ht : splitWord (words w i) with
    | inl z =>
        have hbad := (zero_site_semantics _).mpr ⟨z,ht⟩
        simp [pos] at hbad
    | inr p =>
        obtain ⟨z,c,ds⟩ := p
        exact (positive_cuts (cuts h w i) (words w i) z c ds ht).1

/-- Every authentic prepared finite word reaches the designated moving halt.
Uses ε₀ well-foundedness in Lean, not PA or any finite replay horizon. -/
theorem halts_from_every_prepared_word (h : Int) (w : List Nat) :
    ∃ t, (target.step (target.advance t (encoding6 h w))).2 = .executed false true := by
  let W : Nat → Worm := fun i => (words w i).reverse
  have hs : ∀ i, isAllZero (W i) = false →
      let (Y, _z) := splitTrailingZeros (W i)
      ∃ m p, W (i+1) = cand Y m ++ List.replicate p 0 := by
    intro i p
    exact step_law (words w i) p
  obtain ⟨d,hzero,hpre⟩ := padded_traj_terminates_aux _ W rfl hs
  have e := replay_cuts w h d hpre
  obtain ⟨z,hz⟩ := (zero_site_semantics _).mp hzero
  have eq := split_zero _ _ hz
  refine ⟨clocks w d+(z+2),?_⟩
  rw [advance_add,e,eq]
  exact zero_reaches_halt _ _

#print axioms Stair28.UnaryBattleTermination.halts_from_every_prepared_word
end Stair28.UnaryBattleTermination
