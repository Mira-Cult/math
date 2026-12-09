import Stair28.Cut

namespace Stair28
open TMLib.Generic
open Geometry (LR)

/-- Inclusive right end of the finite zipper word. It need not be occupied,
but the positive source's final explicit U is genuinely live. -/
def Z.rightEnd (z : Z) : Int := z.head + (z.right.length : Int) - 1

theorem Z.end_move (z : Z) (w : Ink) (d : LR) (q : State) (h : z.right ≠ []) :
    (z.move w d q).rightEnd = z.rightEnd := by
  cases z with
  | mk s a l r =>
    cases r with
    | nil => exact False.elim (h rfl)
    | cons x xs =>
      cases d <;> simp [Z.move,Z.rightEnd] <;> omega

theorem Z.head_le_end (z : Z) (h : z.right ≠ []) : z.head ≤ z.rightEnd := by
  cases z with
  | mk s a l r =>
    cases r with
    | nil => exact False.elim (h rfl)
    | cons x xs =>
      simp [Z.rightEnd]
      omega

theorem get_past (xs : List Ink) (i : Nat) (h : xs.length ≤ i) : get xs i = G := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => simp at h
    | succ i =>
      rw [get_cons_succ]
      apply ih
      simpa using h

theorem Z.past_end (z : Z) (x : Int) (hx : z.rightEnd < x) : z.view.tape x = G := by
  have h : z.head ≤ x := by
    dsimp [Z.rightEnd] at hx
    omega
  change z.cells x = G
  rw [Z.cells,if_neg (by omega)]
  apply get_past
  dsimp [Z.rightEnd] at hx
  omega

namespace Path

/-- An implicit right blank outside the explicit right-end fence cannot occur
on a silent path that ends on an explicit cell. The only silent exception
in the path author is the true blank founder, and its very next implicit
right blank would require the actual marked arm. -/
theorem silent_right_nonempty {u v : Z} {π : List Bool} (p : Path u π v)
    (quiet : true ∉ π) (hi : v.right ≠ []) : u.right ≠ [] := by
  induction p with
  | done => exact hi
  | @cons z z' w q d m σ arm access next ih =>
    have nq : true ∉ σ := fun h => quiet (List.mem_cons_of_mem _ h)
    have hm : m = false := by
      cases m with
      | false => rfl
      | true => exact False.elim (quiet (by simp))
    have nn := ih nq hi
    intro hr
    rcases access with hr'|hs|⟨hs,_⟩
    · exact hr' hr
    · have ma := congrArg (Option.any Arm.marked) arm
      simp [hs,Z.read,hr,trans,a,hm] at ma
    · have md := congrArg (Option.map Arm.move) arm
      have hd : d = .right := by
        simpa [hs,Z.read,hr,trans,a,eq_comm] using md
      exact nn (by simp [Z.move,hd,hr])

/-- For every clock in a silent, fully witnessed interval: the genuine
head stays within the original inclusive right end, and the actual tape
is blank at every larger integer coordinate. -/
theorem silent_right_bound {u v : Z} {π : List Bool} (p : Path u π v)
    (quiet : true ∉ π) (hi : v.right ≠ []) :
    ∀ i ≤ π.length,
      (machine.advance i u.view).head ≤ u.rightEnd ∧
        ∀ x > u.rightEnd, (machine.advance i u.view).tape x = G := by
  induction p with
  | done z =>
    intro i h
    have hz : i=0 := by simpa using h
    subst i
    exact ⟨z.head_le_end hi,z.past_end⟩
  | @cons z z' w q d m σ arm accessible next ih =>
    have hq : true ∉ σ := fun h => quiet (List.mem_cons_of_mem _ h)
    intro i bound
    cases i with
    | zero =>
      have hx := (Path.cons arm accessible next).silent_right_nonempty quiet hi
      exact ⟨z.head_le_end hx,z.past_end⟩
    | succ i =>
      rw [Machine.advance,Z.step_move z w d q m arm]
      have hx := (Path.cons arm accessible next).silent_right_nonempty quiet hi
      have eq := z.end_move w d q hx
      rw [← eq]
      exact ih hq hi i (by simpa using bound)

end Path

theorem off_silent (n : Nat) : true ∉ off n := by simp [off]

/-- Exact no-right-exterior theorem for the actual original positive cut.
The bound is the last coordinate of the input word, not a duration bound
or an extrapolation from replay. -/
theorem positive_right_bound (h : Int) (z c : Nat) (ds : List Nat) (e : Exit)
    (he : exit c 0 [] (ds++[0]) = some e) :
    let w := G::run P z ++ run X (c+1) ++ P::blocks (ds++[0])
    let input := (Z.mk FETCH h [] w).view
    let edge := h + (w.length:Int) - 1
    ∀ i ≤ positiveTicks z c e, (machine.advance i input).head ≤ edge ∧
      ∀ x > edge, (machine.advance i input).tape x = G := by
  dsimp
  have p := (positive_path h z c ds e he).silent_right_bound (off_silent _) (List.cons_ne_nil _ _)
  simp only [Z.rightEnd,off_len,blankPadView] at p
  exact p

end Stair28
