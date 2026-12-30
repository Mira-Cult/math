import ArithmeticCalculus.Support
import PrimitiveDescent.Internal.PRDescentProofCode

namespace DescentReview
open Z3Source Aperture.Bridge Aperture.Batch Aperture.Graded.PrimitiveDescent
open Aperture.Code (E unary pair)

theorem tri_le (n : Nat) : n ≤ tri n := by
  cases n <;> simp only [tri] <;> omega

theorem split (x y : Nat) : x ≤ encode x y ∧ y ≤ encode x y := by
  have := tri_le (x+y)
  unfold encode
  omega
grind_pattern split => encode x y

theorem termBound (t : Tm) : Support.term t ≤ Walk.term t + 2 := by
  cases t <;> simp only [Support.term,Support.slots,SortTy.level,Walk.term] <;> grind

theorem formBound (a : Fm) : Support.formula a ≤ Walk.form a + 2 := by
  induction a with
  | eq s x y | mem s x y =>
    have := termBound x
    have := termBound y
    simp only [Support.formula,Support.slots,SortTy.level,Walk.form,Nat.max_le]
    grind
  | _ =>
    simp only [Support.formula,Support.slots,Walk.form,Nat.max_le]
    grind

theorem listBound (xs : List Fm) : Support.formulas xs ≤ Aperture.KB.pack (xs.map Walk.form) + 2 := by
  induction xs with
  | nil => simp [Support.formulas]
  | cons x xs ih =>
    have := formBound x
    simp only [Support.formulas,List.map_cons,Aperture.KB.pack,Nat.max_le]
    grind

theorem sideBound (s : Seq) : Support.side s ≤ Walk.sequent s + 2 := by
  have := listBound s.ant
  have := listBound s.suc
  simp only [Support.side,Walk.sequent,Nat.max_le]
  grind

grind_pattern formBound => Support.formula a
grind_pattern termBound => Support.term t
grind_pattern sideBound => Support.side s

theorem pfBound (p : Pf) : Support.proof p ≤ Walk.proof p+2 := by
  induction p <;>
    simp only [Support.proof,Support.slots,SortTy.level,Walk.proof,Walk.node,Nat.max_le] <;>
    grind

theorem levelBound (p : Pf) : Support.level p ≤ Walk.proof p+2 := by
  have h := pfBound p
  have k : 1 ≤ Walk.proof p := by
    cases p <;> simp only [Walk.proof,Walk.node] <;> grind
  unfold Support.level
  omega

theorem crude (p : Pf) :
    infer (Ctx.empty (Walk.proof p + 2)) p = Support.inferOmega p :=
  Support.above p _ (levelBound p)

def pairGrade : E := pair (.proj 0) (.proj 0)
theorem pairGrade_ok (p : Pf) :
    unary pairGrade (Walk.proof p) = Walk.input (Walk.proof p) p := by
  simp only [pairGrade,Walk.input,clock_code]

#print axioms levelBound
#print axioms crude
#print axioms pairGrade_ok
end DescentReview
