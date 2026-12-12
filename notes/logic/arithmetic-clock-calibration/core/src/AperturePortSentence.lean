import ApertureDiagramExact
import ApertureDiagramTests

/-! A literal positive-trace convention for the stock order sentence.
The verifier receives the trace, the proposed smaller element and then
the proposed larger element. All three are numerical. -/
namespace Aperture.PositivePort
open Z3Source Z3Source.Diagram Bridge Formula Names
variable {k : Nat}

def args (t y x : NumTm) : Terms 3 :=
  terms t (terms y (terms x Fin.elim0))

def accept (p : PR 3) (t y x : NumTm) :=
  represent p (args t y x) (.succ .zero)

def positive (p : PR 3) := Fm.ex .nat (accept p (.var 0) (.var 1) (.var 2))

def Stops (M : Henkin k) (p : PR 3) :=
  ∀ G, Single M G → ∃ i x y, M.truth (record G i x) ∧
    M.truth (record G (.succ i) y) ∧ ¬ ∃ t, M.truth (accept p t y x)

def Checked (k : Nat) (p : PR 3) :=
  ∃ d, infer (Ctx.empty k) d = some ⟨[],[WO (positive p)]⟩

theorem plane (p : PR 3) : Plane (WO (positive p)) := by
  unfold WO
  exact Plane.set (Plane.arrow
    (Plane.both (Plane.every (Plane.some (Plane.pair _ _))) (Plane.every (Plane.every (Plane.every
      (Plane.arrow (Plane.both (Plane.pair _ _) (Plane.pair _ _)) (Plane.eq _ _))))))
    (Plane.some (Plane.some (Plane.some (Plane.both (Plane.pair _ _)
      (Plane.both (Plane.pair _ _) (show Plane (.neg (positive p)) from
        fun n r t => Plane.some (Plane.represented p (args (.var 0) (.var 1) (.var 2))
          (.succ .zero)) n r t)))))))

theorem fits (g : 2 ≤ k) (p : PR 3) : (WO (positive p)).wf (Ctx.empty k) = true := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [Nat.add_comm]
  refine (plane p 0 0 (List.replicate j 0)).trans ?_
  have ok : FormOK 4 1 (accept p (.var 0) (.var 1) (.var 2)) := by
    unfold accept
    refine representOK p ?_ rfl
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ l =>
        cases l using Fin.cases with
        | zero => rfl
        | succ r => exact Fin.elim0 r
  change FormOK 0 0 (WO (positive p))
  apply allR
  apply implies
  · rfl
  · exact both (n := 3) (r := 1) (a := graph (.var 2) (.var 1))
      (b := .and (graph (.succ (.var 2)) (.var 0)) (.neg (positive p))) rfl
      (both rfl ok)

theorem linkAt (p : PR 3) (G : Nat) (i x y t : NumTm) :
    fill 0 t (fill 1 (y.lift 0) (fill 2 ((x.lift 0).lift 0)
      (fill 3 (((i.lift 0).lift 0).lift 0)
      (assign 0 G (accept p (.var 0) (.var 1) (.var 2)))))) = accept p t y x := by
  unfold accept
  rw [assignRep,fillRep,fillRep,fillRep,fillRep]
  congr 1
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ l =>
    cases l using Fin.cases with
    | zero => exact strip y t
    | succ u =>
      cases u using Fin.cases with
      | zero => exact (congrArg (slot 0 t) (strip2 x (y.lift 0))).trans (strip x t)
      | succ v => exact Fin.elim0 v

theorem means (M : Henkin k) (p : PR 3) : Says M (WO (positive p)) (Stops M p) := by
  unfold WO Stops
  apply Says.everySet
  intro G
  apply Says.arr
  · unfold Single
    apply Says.conj
    · apply Says.everyN
      intro i
      apply Says.someN
      intro x
      change Says M (record G (slot 0 x (i.lift 0)) x) (M.truth (record G i x))
      rw [strip]
      exact .same _
    · apply Says.everyN
      intro i
      apply Says.everyN
      intro x
      apply Says.everyN
      intro y
      apply Says.arr
      · apply Says.conj
        · change Says M (record G (slot 0 y (slot 1 (x.lift 0) ((i.lift 0).lift 0)))
            (slot 0 y (x.lift 0))) (M.truth (record G i x))
          rw [strip2,strip,strip]
          exact .same _
        · change Says M (record G (slot 0 y (slot 1 (x.lift 0) ((i.lift 0).lift 0))) y)
            (M.truth (record G i y))
          rw [strip2,strip]
          exact .same _
      · change Says M (.eqN (slot 0 y (x.lift 0)) y) (M.truth (.eqN x y))
        rw [strip]
        exact .same _
  · apply Says.someN
    intro i
    apply Says.someN
    intro x
    apply Says.someN
    intro y
    apply Says.conj
    · change Says M (record G (slot 0 y (slot 1 (x.lift 0) ((i.lift 0).lift 0)))
        (slot 0 y (x.lift 0))) (M.truth (record G i x))
      rw [strip2,strip,strip]
      exact .same _
    · apply Says.conj
      · change Says M (record G (.succ (slot 0 y (slot 1 (x.lift 0) ((i.lift 0).lift 0)))) y)
          (M.truth (record G (.succ i) y))
        rw [strip2,strip]
        exact .same _
      · apply Says.neg
        apply Says.someN
        intro t
        exact fun _ => iff_of_eq (congrArg M.truth (linkAt p G i x y t))

theorem checkedIff (p : PR 3) (g : 2 ≤ k) : Checked k p ↔ ∀ M : Henkin k, Stops M p := by
  unfold Checked
  rw [iffHenkin (fits g p)]
  exact forall_congr' fun M => means M p ⟨Ctx.empty k, by simp [Ctx.empty], fits g p⟩

end Aperture.PositivePort
