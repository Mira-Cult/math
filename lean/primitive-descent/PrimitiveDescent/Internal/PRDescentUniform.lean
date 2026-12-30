import PrimitiveDescent.Internal.PRDescentGenerate

/-! One ternary comparator for all fixed grades. On the *entire*
    domain this is the old bare-g comparator. On the generated codes
    no semantic rank result (or even that equality theorem) is needed. -/
namespace Aperture.Graded.PrimitiveDescent.Encoded
open Aperture.Bridge Aperture.Levels
open Aperture.Batch hiding fork
open Aperture.Code (ltIf eqIf one two first inc pair runOne runTwo runLt runEq
  runFirst runInc runPair)

def cmp : PR 3 :=
  let g : PR 3 := .proj 0
  let y : PR 3 := .proj 1
  let x : PR 3 := .proj 2
  ltIf (one first y) (one first x) (inc .zero)
    (eqIf (one first y) (one first x)
      (two Wide.literal (pair g (inc y)) (pair g (inc x))) .zero)

def compareAt (g y x : Nat) := cmp.eval (cons g (cons y (cons x Fin.elim0)))

theorem compareSpec (g y x : Nat) : compareAt g y x =
    if (decode y).1 < (decode x).1 then 1 else
    if (decode y).1 = (decode x).1 then
      test Wide.literal (encode g (y+1)) (encode g (x+1)) else 0 := by
  unfold compareAt cmp
  rw [runLt,runEq,runOne,runFirst,runOne,runFirst,runInc,runTwo,runPair,runPair,runInc,runInc]
  rfl

/-- Optional comparison on *all* inputs. Wide.gradeSlice uses an
    established semantic theorem; uniformDown below does not. -/
theorem sameComparator (g y x : Nat) :
    compareAt g y x = test (Widths.bare g) y x := by
  rw [compareSpec,Wide.gradeSlice]
  unfold test Widths.bare Widths.fork Omega.along
  rw [runLt,runEq,Omega.keyCode,Omega.keyCode,runTwo,runInc,runOne,runOne]
  rfl

variable {g d : Nat}

theorem uniformDown (b : Raw.Body g d) (n : Nat) (h : Ready b Graded.start (n+1)) :
    compareAt g (test fixed (n+1) (seed b)) (test fixed n (seed b)) = 1 := by
  have t : Ready b Graded.start n := fun i hi => h i (Nat.lt_succ_of_lt hi)
  rw [compareSpec,fixedSpec _ _ h,fixedSpec _ _ t]
  simp only [fixedStage,decoded,Nat.lt_irrefl,ite_false,ite_true]
  exact (finiteTick b n h).2.2

/-- A syntactic certificate interface, deliberately not assuming
    termination or a semantic relation into an ordinal. -/
structure Cover (b : Raw.Body g d) (P : Raw.Config g d → Prop) : Prop where
  initial : P Graded.start
  live : ∀ q, P q → active q
  tickClosed : ∀ q, P q → P (tick b q)

theorem everyPrefix {b : Raw.Body g d} {P} (c : Cover b P) (n : Nat) :
    Ready b Graded.start n := by
  intro j _
  apply c.live
  have a (i : Nat) (q : Raw.Config g d) (h : P q) : P (after b q i) := by
    induction i generalizing q with
    | zero => exact h
    | succ i ih => exact ih _ (c.tickClosed q h)
  exact a j _ c.initial

def compose (F : PR 2) (buildCode : PR 1) : PR 2 := two F (.proj 0) (one buildCode (.proj 1))

theorem composeSpec (F : PR 2) (buildCode : PR 1) (n p : Nat) :
    test (compose F buildCode) n p = test F n (Aperture.Code.unary buildCode p) := by
  unfold test compose
  rw [runTwo,runOne]
  rfl

/-- To use this theorem on a proof code p one must actually construct
    the translation and the syntactic cover. See logical.md / physical.md.
    No such premises are claimed as formalized here. -/
theorem fromCover (buildCode : PR 1) (p : Nat) (b : Raw.Body g d) {P}
    (built : Aperture.Code.unary buildCode p = seed b) (c : Cover b P) (n : Nat) :
    compareAt g (test (compose fixed buildCode) (n+1) p) (test (compose fixed buildCode) n p) = 1 ∧
    test Wide.literal (test (compose allGrades buildCode) (n+1) p)
      (test (compose allGrades buildCode) n p) = 1 := by
  simp only [composeSpec,built]
  have h := everyPrefix c (n+1)
  exact ⟨uniformDown b n h,(descent b n h).2⟩

#print axioms cmp
#print axioms sameComparator
#print axioms fromCover
end Aperture.Graded.PrimitiveDescent.Encoded
