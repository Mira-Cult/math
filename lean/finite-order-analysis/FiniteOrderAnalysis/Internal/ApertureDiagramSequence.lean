import ArithmeticSemantics.Diagram.Ready
import FiniteOrderAnalysis.Internal.ApertureDiagramRepresent

/-! Stock WO in one Henkin diagram. Quantification ranges over parameter
terms. In particular this is not the standard-model formulaSpec. -/
namespace Aperture.Names
open Bridge Formula Z3Source Z3Source.Diagram

variable {k : Nat}

def record (G : Nat) (i x : NumTm) :=
  Fm.memN (.add (.mul (.add i x) (.add i x)) i) G

def Single (M : Henkin k) (G : Nat) :=
  (∀ i : NumTm, ∃ x : NumTm, M.truth (record G i x)) ∧
  (∀ i x y, M.truth (record G i x) ∧ M.truth (record G i y) → M.truth (.eqN x y))

def relation (p : PR 2) (y x : NumTm) :=
  represent p (terms y (terms x Fin.elim0)) (.succ .zero)

def Terminates (M : Henkin k) (p : PR 2) :=
  ∀ G, Single M G → ∃ i x y,
    M.truth (record G i x) ∧ M.truth (record G (.succ i) y) ∧ ¬M.truth (relation p y x)

theorem strip (x u : NumTm) : slot 0 u (x.lift 0) = x := by
  induction x <;> simp_all [slot,NumTm.lift,NumTm.subst]

theorem strip2 (x u : NumTm) : slot 1 u ((x.lift 0).lift 0) = x.lift 0 := by
  induction x <;> simp_all [slot,NumTm.lift,NumTm.subst]

theorem link (p : PR 2) (G : Nat) (i x y : NumTm) :
    fill 0 y (fill 1 (x.lift 0) (fill 2 ((i.lift 0).lift 0)
      (assign 0 G (formula p)))) = relation p y x := by
  unfold formula relation
  rw [assignRep,fillRep,fillRep,fillRep]
  congr 1
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ l =>
    cases l using Fin.cases with
    | zero => exact strip x y
    | succ t => exact Fin.elim0 t

theorem says (M : Henkin k) (p : PR 2) : Says M (WO (formula p)) (Terminates M p) := by
  unfold WO Terminates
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
        change Says M (fill 0 y (fill 1 (x.lift 0) (fill 2 ((i.lift 0).lift 0)
          (assign 0 G (formula p))))) (M.truth (relation p y x))
        rw [link]
        exact .same _

theorem closedAt (p : PR 2) (g : 3 ≤ k) : (WO (formula p)).wf (Ctx.empty k) = true := by
  induction g with
  | refl => exact closedWO _
  | @step n _ h =>
    have t := Fm.wf_embedNext h
    simpa only [Ctx.empty,Ctx.embedNext,List.replicate_succ'] using t

theorem stock (p : PR 2) (g : 3 ≤ k) (a : ∀ M : Henkin k, Terminates M p) :
    ∃ q : Pf, infer (Ctx.empty k) q = some ⟨[],[WO (formula p)]⟩ :=
  henkin (closedAt p g) (fun M => (says M p
    ⟨Ctx.empty k,by simp [Ctx.empty],closedAt p g⟩).mpr (a M))

#print axioms stock
end Aperture.Names

