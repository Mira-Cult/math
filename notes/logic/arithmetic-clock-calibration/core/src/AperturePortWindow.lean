import AperturePortTransfer

/-! Bounded searches on standard numbers. A window records a stage
with a positive certificate in either direction for each unequal pair. -/
namespace Aperture.PositivePort
open Bridge Code Batch
variable {n : Nat}

def yes : PR n := inc .zero

theorem evYes (xs : Fin n → Nat) : yes.eval xs = 1 := rfl
theorem evZero (xs : Fin n → Nat) : PR.zero.eval xs = 0 := rfl
theorem evProj (i : Fin n) (xs) : (PR.proj i).eval xs = xs i := rfl

def skip (p : PR n) : PR (n+1) := .comp p fun i => .proj i.succ

theorem evSkip (p : PR n) (t : Nat) (xs) : (skip p).eval (cons t xs) = p.eval xs := rfl

/-- The most recent hit, stored as a successor. Zero denotes no hit. -/
def seek (p : PR (n+1)) : PR (n+1) :=
  .recN .zero (eqIf (skip p) yes (inc (.proj 1)) (.proj 0))

theorem seekNext (p : PR (n+1)) (j : Nat) (xs) :
    (seek p).eval (cons (j+1) xs) =
      if p.eval (cons j xs) = 1 then j+1 else (seek p).eval (cons j xs) := by
  change (eqIf (skip p) yes (inc (.proj 1)) (.proj 0)).eval
      (cons ((seek p).eval (cons j xs)) (cons j xs)) = _
  rw [runEq,evSkip,evYes]
  rfl

theorem hit (p : PR (n+1)) (j : Nat) (xs) :
    (seek p).eval (cons j xs) ≠ 0 ↔ ∃ i < j, p.eval (cons i xs) = 1 := by
  induction j with
  | zero =>
    change (0:Nat) ≠ 0 ↔ _
    simp
  | succ j ih =>
    rw [seekNext]
    split
    next h => exact ⟨fun _ => ⟨j,Nat.lt_succ_self _,h⟩,fun _ => Nat.succ_ne_zero _⟩
    next h =>
      rw [ih]
      constructor
      · rintro ⟨i,e,u⟩
        exact ⟨i,Nat.lt_succ_of_lt e,u⟩
      · rintro ⟨i,e,u⟩
        have : i ≠ j := by rintro rfl; contradiction
        exact ⟨i,by omega,u⟩

theorem chose (p : PR (n+1)) (j : Nat) (xs)
    (h : (seek p).eval (cons j xs) ≠ 0) :
    p.eval (cons ((seek p).eval (cons j xs)-1) xs) = 1 := by
  induction j with
  | zero => exact (h rfl).elim
  | succ j ih =>
    rw [seekNext] at h ⊢
    split at h <;> rename_i e
    · rw [ite_eq_left e]; exact e
    · rw [ite_eq_right e]; exact ih h

def stage (b : PR n) (p : PR (n+1)) : PR n :=
  .comp (seek p) (Fin.cases b fun i => .proj i)

theorem evStage (b : PR n) (p : PR (n+1)) (xs) :
    (stage b p).eval xs = (seek p).eval (cons (b.eval xs) xs) := by
  rw [stage,PR.eval]
  congr 1; funext i; cases i using Fin.cases <;> rfl

def anyBefore (b : PR n) (p : PR (n+1)) :=
  chooseZero (stage b p) .zero yes

def rejectBit (p : PR n) := eqIf p yes .zero yes

def allBefore (b : PR n) (p : PR (n+1)) :=
  chooseZero (stage b (rejectBit p)) yes .zero

theorem rejected (p : PR n) (xs) : (rejectBit p).eval xs = 1 ↔ p.eval xs ≠ 1 := by
  rw [rejectBit,runEq,evYes,evZero]
  split <;> simp_all

theorem found (b : PR n) (p : PR (n+1)) (xs) :
    (anyBefore b p).eval xs = 1 ↔ ∃ i < b.eval xs, p.eval (cons i xs) = 1 := by
  rw [anyBefore,runChoose,evStage,evZero,evYes,←hit]
  split <;> simp_all

theorem allSeen (b : PR n) (p : PR (n+1)) (xs) :
    (allBefore b p).eval xs = 1 ↔ ∀ i < b.eval xs, p.eval (cons i xs) = 1 := by
  rw [allBefore,runChoose,evStage,evZero,evYes]
  have e := hit (rejectBit p) (b.eval xs) xs
  simp only [rejected] at e
  split
  next h =>
    refine ⟨fun _ i l => ?_,fun _ => rfl⟩
    exact Classical.byContradiction fun u => e.mpr ⟨i,l,u⟩ h
  next h =>
    obtain ⟨i,l,u⟩ := e.mp h
    exact ⟨fun h => (nomatch h),fun v => (u (v i l)).elim⟩

def eval3 (p : PR 3) (t y x : Nat) :=
  p.eval (cons t (cons y (cons x Fin.elim0)))

theorem evInvoke (p : PR 3) (t y x : PR n) (xs) :
    (invoke p t y x).eval xs = eval3 p (t.eval xs) (y.eval xs) (x.eval xs) := by
  rw [invoke,PR.eval,eval3]
  congr 1
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ l =>
    cases l using Fin.cases with
    | zero => rfl
    | succ v =>
      cases v using Fin.cases with
      | zero => rfl
      | succ z => exact Fin.elim0 z

end Aperture.PositivePort

namespace Aperture.PositivePort
open Bridge Code Batch

def E (p : PR 3) (y x : Nat) := ∃ t, eval3 p t y x = 1

def Complete (p : PR 3) (n s : Nat) :=
  ∀ i < n+1, ∀ j < i, ∃ t < s+1, eval3 p t j i = 1 ∨ eval3 p t i j = 1

def First (p : PR 3) (n s : Nat) :=
  Complete p n s ∧ ∀ t < s, ¬Complete p n t

def Valid (p : PR 3) (c : Nat) := First p (decode c).1 (decode c).2

def either (p : PR 3) : PR 5 :=
  eqIf (invoke p (.proj 0) (.proj 1) (.proj 2)) yes yes
    (invoke p (.proj 0) (.proj 2) (.proj 1))

def window (p : PR 3) : PR 2 :=
  allBefore (inc (.proj 0)) (allBefore (.proj 0) (anyBefore (inc (.proj 3)) (either p)))

def flag (p : PR 3) : PR 1 :=
  let now := two (window p) first second
  let prior := two (window p) (skip first) (.proj 0)
  eqIf now yes (allBefore second (rejectBit prior)) .zero

def trial (p : PR 3) : PR 3 :=
  invoke p (.proj 0) (one first (.proj 1)) (one first (.proj 2))

def witness (p : PR 3) : PR 2 :=
  one pred (stage (inc (add (.proj 0) (.proj 1))) (trial p))

def comparator (p : PR 3) : PR 2 := port p (flag p) first (witness p)

theorem windowOk (p : PR 3) (n s : Nat) :
    test (window p) n s = 1 ↔ Complete p n s := by
  unfold test window Complete
  rw [allSeen]
  refine forall_congr' fun i => imp_congr Iff.rfl ?_
  rw [allSeen]
  refine forall_congr' fun j => imp_congr Iff.rfl ?_
  rw [found]
  refine exists_congr fun t => and_congr Iff.rfl ?_
  rw [either,runEq,evYes,evInvoke,evInvoke]
  change (if eval3 p t j i = 1 then 1 else eval3 p t i j) = 1 ↔ _
  split <;> simp_all

theorem liveCode (p : PR 3) (c : Nat) :
    unary (flag p) c ≠ 0 ↔ Valid p c := by
  unfold unary flag
  rw [runEq,evYes,evZero,runTwo]
  change (if test (window p) (unary first c) (unary second c) = 1 then _ else 0) ≠ 0 ↔ _
  rw [runFirst,runSecond]
  split
  next h =>
    have now := (windowOk p _ _).mp h
    rw [Valid,First,and_iff_right now]
    have bit (b : PR 1) (q : PR 2) (xs) :
        (allBefore b q).eval xs ≠ 0 ↔ (allBefore b q).eval xs = 1 := by
      rw [allBefore,runChoose,evZero,evYes];split <;> simp
    rw [bit,allSeen]
    change (∀ t < unary second c, _) ↔ _
    rw [runSecond]
    refine forall_congr' fun t => imp_congr Iff.rfl ?_
    rw [rejected,runTwo,evSkip]
    change test (window p) (unary first c) t ≠ 1 ↔ _
    rw [runFirst,Ne,windowOk]
  next h => exact ⟨fun z => (z rfl).elim,fun v => (h ((windowOk p _ _).mpr v.1)).elim⟩

theorem runTrial (p : PR 3) (t b a : Nat) :
    (trial p).eval (cons t (cons b (cons a Fin.elim0))) =
      eval3 p t (decode b).1 (decode a).1 := by
  rw [trial,evInvoke,runOne,runOne,runFirst,runFirst]
  rfl

theorem obtains (p : PR 3) (b a : Nat)
    (e : ∃ t ≤ b+a, eval3 p t (decode b).1 (decode a).1 = 1) :
    eval3 p (test (witness p) b a) (decode b).1 (decode a).1 = 1 := by
  rw [test,witness,runOne,runPred,evStage,runInc,runAdd,←runTrial]
  apply chose
  obtain ⟨t,h,u⟩ := e
  exact (hit _ _ _).mpr ⟨t,Nat.lt_succ_of_le h,(runTrial _ _ _ _).trans u⟩

end Aperture.PositivePort
