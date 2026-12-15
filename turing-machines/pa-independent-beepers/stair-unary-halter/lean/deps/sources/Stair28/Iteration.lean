import Stair28.Word

namespace Stair28
open TMLib.Generic

/-- A settled reverse word is followed by the real outer protector. -/
def encoding (h : Int) (w : List Nat) : Configuration :=
  (Z.mk FETCH h [] (G::blocks (w++[0]))).view

abbrev Split := Sum Nat (Nat × Nat × List Nat)

def splitWord : List Nat → Split
  | [] => .inl 0
  | (0::w) =>
    match splitWord w with
    | .inl z => .inl (z+1)
    | .inr (z,c,ds) => .inr (z+1,c,ds)
  | ((c+1)::w) => .inr (0,c,w)

theorem split_zero (w : List Nat) (z : Nat) (he : splitWord w = .inl z) :
    w = List.replicate z 0 := by
  induction w generalizing z with
  | nil => simp [splitWord] at he; subst z; rfl
  | cons x w ih =>
    cases x with
    | zero =>
      cases h : splitWord w with
      | inl a =>
        simp [splitWord,h] at he
        subst z
        rw [ih _ h,List.replicate_succ]
      | inr a =>
        rcases a with ⟨a,b,c⟩
        simp [splitWord,h] at he
    | succ x => simp [splitWord] at he

theorem split_pos (w : List Nat) (z c : Nat) (ds : List Nat)
    (he : splitWord w = .inr (z,c,ds)) :
    w = List.replicate z 0 ++ (c+1)::ds := by
  induction w generalizing z c ds with
  | nil => simp [splitWord] at he
  | cons x w ih =>
    cases x with
    | zero =>
      cases h : splitWord w with
      | inl a => simp [splitWord,h] at he
      | inr a =>
        rcases a with ⟨u,v,s⟩
        simp [splitWord,h] at he
        rcases he with ⟨rfl,rfl,rfl⟩
        rw [ih _ _ _ h,List.replicate_succ]
        rfl
    | succ x =>
      simp [splitWord] at he
      rcases he with ⟨rfl,rfl,rfl⟩
      rfl

structure CutStep where
  word : List Nat
  shift : Int
  ticks : Nat
  mark : Option Nat
deriving Repr

def action (w : List Nat) : CutStep :=
  match splitWord w with
  | .inl z => ⟨[0,z+1],-2,4*z+12,some (z+2)⟩
  | .inr (z,c,ds) =>
    let e := (exit c 0 [] (ds++[0])).getD ⟨0,0,[],[]⟩
    let p := (plan c [c] (ds++[0])).getD ([c],[0])
    let glyphs := (tile (blocks p.1) (z+1)).take (z+1)
    let v := extendRev glyphs (0::p.1.reverse++p.2.dropLast)
    ⟨List.replicate (xcount e.queue) 0 ++ v, -1-xcount e.queue,
      positiveTicks z c e, none⟩

theorem off_get (n i : Nat) (hi : i < (off n).length) : (off n)[i] = false := by simp [off]

theorem restart_word_get (n p i : Nat)
    (h : i < (false :: (off n ++ [true] ++ off p)).length) :
    (false :: (off n ++ [true] ++ off p))[i] = true ↔ i=n+1 := by
  rw [← Option.some_inj, ← List.getElem?_eq_getElem h]
  cases i with
  | zero => simp
  | succ i =>
    simp only [List.getElem?_cons_succ,List.append_assoc]
    by_cases hb : i < n
    · have hi : i < (off n).length := by simpa using hb
      rw [List.getElem?_append_left hi]
      simp [off,hb]
      omega
    · have hi : (off n).length ≤ i := by simpa using hb
      rw [List.getElem?_append_right hi,off_len]
      cases hz : i-n with
      | zero =>
        have eq : i=n := by omega
        simp [eq]
      | succ j =>
        have neq : i ≠ n := by omega
        simp [off,List.getElem?_replicate,neq]

/-- The exact one-cut simulation includes every observation, not just a
one-way map from word-level restarts to native marks. -/
theorem cut_sound (h : Int) (w : List Nat) :
    let p := action w
    p.word ≠ [] ∧ 0 < p.ticks ∧
      machine.advance p.ticks (encoding h w) = encoding (h+p.shift) p.word ∧
      ∀ i < p.ticks,
        (machine.step (machine.advance i (encoding h w))).2.beep = true ↔ p.mark=some i := by
  dsimp
  cases he : splitWord w with
  | inl z =>
    have ew := split_zero w z he
    subst w
    simp only [action,he]
    have eh : encoding h (List.replicate z 0) = (Z.mk FETCH h [] (G::run P (z+1))).view := by
      simp only [encoding,blocks_zero_pad,blocks,run_zero,List.nil_append]
      rw [run_snoc]
      rfl
    have route := restart h z
    have elapsed := route.advance
    rw [restart_ticks] at elapsed
    rw [eh]
    refine ⟨List.cons_ne_nil _ _,by omega,?_,?_⟩
    · simpa only [show h-2=h+(-2) by omega,encoding,blocks,List.singleton_append,run_zero,
        List.nil_append,List.cons_append,List.append_assoc] using elapsed
    · intro i hi
      have ob := route.observation (k:=i) (by rwa [restart_ticks])
      rw [ob,restart_word_get]
      simp only [Option.some.injEq]
      omega
  | inr a =>
    rcases a with ⟨z,c,ds⟩
    obtain ⟨e,ee⟩ := exit_some c 0 [] ds
    obtain ⟨B,older,V,pp,vv,vn,m,eq⟩ := positive_canonical z c ds e ee
    have inEq : encoding h w =
      (Z.mk FETCH h [] (G::run P z ++ run X (c+1) ++ P::blocks (ds++[0]))).view := by
      rw [split_pos w z c ds he]
      simp only [encoding,List.append_assoc,List.cons_append,blocks_zero_pad,blocks]
    have drop : (older++[0]).dropLast = older := by simp
    simp only [action,he,ee,pp,Option.getD_some,drop,← vv]
    have out := positive_literal h z c ds e ee
    change machine.advance (positiveTicks z c e)
        (Z.mk FETCH h [] (G::run P z ++ run X (c+1) ++ P::blocks (ds++[0]))).view =
      (Z.mk FETCH (h-1-xcount e.queue) [] (G::positiveTape z e)).view ∧ _
      at out
    refine ⟨by intro bad; exact vn (List.append_eq_nil_iff.mp bad).2, ?_, ?_, ?_⟩
    · simp only [positiveTicks]
      omega
    · rw [inEq,out.1,eq,m]
      simp only [encoding]
      have hh : h-1-(B.sum:Int)=h+(-1-B.sum) := by omega
      rw [hh]
    · intro i hi
      rw [inEq,out.2 i hi]
      simp


theorem action_mark_bound (w : List Nat) (i : Nat) (h : (action w).mark = some i) :
    i < (action w).ticks := by
  cases he : splitWord w with
  | inl z =>
    simp [action,he] at h
    simp only [action,he]
    omega
  | inr p =>
    rcases p with ⟨z,c,ds⟩
    simp [action,he] at h

theorem action_mark_zero (w : List Nat) :
    (action w).mark.isSome = true ↔ ∃ z, splitWord w = .inl z := by
  cases he : splitWord w with
  | inl z => simp [action,he]
  | inr p => rcases p with ⟨z,c,ds⟩; simp [action,he]

theorem advance_add (m n : Nat) (c : Configuration) :
    machine.advance (m+n) c = machine.advance n (machine.advance m c) := by
  induction m generalizing c with
  | zero => simp [Machine.advance]
  | succ m ih => simpa [Nat.succ_add,Machine.advance] using ih ((machine.step c).1)

structure Site where
  head : Int
  word : List Nat
  atTick : Nat
deriving Repr

/-- Chronological cut schedule, starting just after the true eight-move
blank founder. No arithmetic well-foundedness is needed for this total
primitive recursion on the number of finite cuts. -/
def sites : Nat → Site
  | 0 => ⟨-2,[0,0],8⟩
  | k+1 =>
      let old := sites k
      let step := action old.word
      ⟨old.head+step.shift,step.word,old.atTick+step.ticks⟩

def siteTime (k : Nat) : Nat := (sites k).atTick
def siteWord (k : Nat) : List Nat := (sites k).word

theorem site_step (k : Nat) : siteTime (k+1) = siteTime k + (action (siteWord k)).ticks := rfl

theorem site_word_nonempty (k : Nat) : siteWord k ≠ [] := by
  cases k with
  | zero => decide
  | succ k => exact (cut_sound (sites k).head (siteWord k)).1

theorem site_time_gt (k : Nat) : siteTime k < siteTime (k+1) := by
  have h := (cut_sound (sites k).head (siteWord k)).2.1
  rw [site_step]
  omega

theorem site_time_ge (k : Nat) : k+8 ≤ siteTime k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := site_time_gt k
    omega

theorem site_correct (k : Nat) :
    machine.run (siteTime k) = encoding (sites k).head (siteWord k) := by
  induction k with
  | zero => exact cold_advance
  | succ k ih =>
    have hc := (cut_sound (sites k).head (siteWord k)).2.2.1
    change machine.run (siteTime k + (action (siteWord k)).ticks) =
      encoding ((sites k).head + (action (siteWord k)).shift) (action (siteWord k)).word
    rw [Machine.run,advance_add]
    change machine.advance (action (siteWord k)).ticks (machine.run (siteTime k)) = _
    rw [ih]
    exact hc

theorem site_event (k i : Nat) (h : i < (action (siteWord k)).ticks) :
    machine.eventSystem.BeepAt (siteTime k+i) ↔ (action (siteWord k)).mark = some i := by
  rw [machine.eventSystem_beep,Machine.run,advance_add]
  change (machine.step (machine.advance i (machine.run (siteTime k)))).2.beep = true ↔ _
  rw [site_correct]
  exact (cut_sound (sites k).head (siteWord k)).2.2.2 i h

theorem site_index (t k : Nat) (base : 8 ≤ t) (bound : t < siteTime (k+1)) :
    ∃ j ≤ k, siteTime j ≤ t ∧ t < siteTime (j+1) := by
  induction k with
  | zero => exact ⟨0,by omega,base,bound⟩
  | succ k ih =>
    by_cases before : t < siteTime (k+1)
    · obtain ⟨j,hj,hl,hr⟩ := ih before
      exact ⟨j,by omega,hl,hr⟩
    · exact ⟨k+1,by omega,by omega,bound⟩

theorem cold_event (t : Nat) (h : t < 8) : machine.eventSystem.BeepAt t ↔ t=1 := by
  rw [machine.eventSystem_beep]
  have he := cold_path.observation (k:=t) (by exact h)
  rw [Z.blank_view] at he
  change (machine.step (machine.run t)).2.beep = _ at he
  rw [he]
  exact restart_word_get 0 6 t h

/-- Complete observation theorem for the original cold run, in both
directions and at every integer clock. There is no unreachable event
between cuts. -/
theorem every_event (t : Nat) :
    machine.eventSystem.BeepAt t ↔ t=1 ∨
      ∃ k i, t=siteTime k+i ∧ (action (siteWord k)).mark=some i := by
  constructor
  · intro yes
    by_cases cold : t < 8
    · exact Or.inl ((cold_event t cold).mp yes)
    · have ub : t < siteTime (t+1) := by have hh := site_time_ge (t+1); omega
      obtain ⟨k,_,left,right⟩ := site_index t t (by omega) ub
      let i := t-siteTime k
      have eq : t = siteTime k+i := by dsimp [i]; omega
      rw [site_step] at right
      have bi : i < (action (siteWord k)).ticks := by omega
      rw [eq] at yes
      exact Or.inr ⟨k,i,eq,(site_event k i bi).mp yes⟩
  · rintro (rfl|⟨k,i,rfl,ok⟩)
    · exact (cold_event 1 (by omega)).mpr rfl
    · exact (site_event k i (action_mark_bound _ _ ok)).mpr ok

/-- Recurrence here means unbounded observations, not ordinary nonhalting. -/
def NativeRecurs : Prop := ∀ n, ∃ t ≥ n, machine.eventSystem.BeepAt t
def WordRecurs : Prop := ∀ n, ∃ k ≥ n, ∃ z, splitWord (siteWord k) = .inl z

theorem time_mono {x y : Nat} (h : x ≤ y) : siteTime x ≤ siteTime y := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (Nat.le_of_lt (site_time_gt _))

theorem native_iff_word : NativeRecurs ↔ WordRecurs := by
  constructor
  · intro recurrence n
    obtain ⟨t,ht,beep⟩ := recurrence (siteTime n)
    have ht3 := site_time_ge n
    rcases (every_event t).mp beep with hc|⟨k,i,eq,mark⟩
    · omega
    · have bound := action_mark_bound _ _ mark
      have kn : n ≤ k := by
        by_cases yes : n ≤ k
        · exact yes
        · exfalso
          have mono := time_mono (x:=k+1) (y:=n) (by omega)
          rw [site_step] at mono
          omega
      have wz := (action_mark_zero (siteWord k)).mp (by simp [mark])
      exact ⟨k,kn,wz⟩
  · intro recurrence n
    obtain ⟨k,hk,z,hz⟩ := recurrence n
    have m : (action (siteWord k)).mark = some (z+2) := by simp [action,hz]
    have h := site_time_ge k
    exact ⟨siteTime k+(z+2),by omega,(every_event _).mpr (Or.inr ⟨k,z+2,rfl,m⟩)⟩

end Stair28
