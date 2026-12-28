import PRALogic.RowRoster
import ArithmeticCoding.Numeric

set_option autoImplicit false
namespace PRALogic.Tests.RowRoster
open Aperture.Bridge (PR)
open Aperture.Code (one ltIf constant)
open Aperture.PRA.RowRoster

/-- The literal branchAt of StockSponsorPRADelayedDispatch, with its
original opcode program left as a PR syntax parameter. -/
def branchAt (opcode : PR 1) (i : Nat) (yes no : PR 3) : PR 3 :=
  ltIf (one opcode (.proj 0)) (constant i) yes no

/-- The original ten-emitter syntax of Delayed.propositional. The
emitters are represented by their actual PR3 program parameters. -/
def legacy (opcode : PR 1) (r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 : PR 3) : PR 3 :=
  branchAt opcode 10 r9
    (branchAt opcode 11 r10
    (branchAt opcode 12 r11
    (branchAt opcode 13 r12
    (branchAt opcode 14 r13
    (branchAt opcode 15 r14
    (branchAt opcode 16 r15
    (branchAt opcode 17 r16
    (branchAt opcode 18 r17 r18))))))))

theorem originalProgram (opcode : PR 1) (r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 : PR 3) :
    dispatch (branchAt opcode) 9 r9 [r10,r11,r12,r13,r14,r15,r16,r17,r18] =
      legacy opcode r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 := rfl

theorem originalEntries (r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 : PR 3) :
    entries 9 [r9,r10,r11,r12,r13,r14,r15,r16,r17,r18] =
      [(9,r9),(10,r10),(11,r11),(12,r12),(13,r13),
       (14,r14),(15,r15),(16,r16),(17,r17),(18,r18)] := rfl

/-- Exact theorem schema of StockSponsorPRADelayedPropositional.logical.
A local arbitrary-model Row and combine law parameterize the proof;
each literal row premise is required. This is a schema replay, not
an import/replay of the historical large closure. -/
theorem logical (opcode : PR 1) (Row : Nat → PR 3 → Prop)
    (combine : BranchLaw Row (branchAt opcode))
    (r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 : PR 3)
    (negLeft : Row 9 r9) (row10 : Row 10 r10) (row11 : Row 11 r11)
    (row12 : Row 12 r12) (row13 : Row 13 r13) (row14 : Row 14 r14)
    (row15 : Row 15 r15) (row16 : Row 16 r16) (row17 : Row 17 r17)
    (row18 : Row 18 r18) (j : Nat) (lo : 9 ≤ j) (hi : j < 19) :
    Row j (legacy opcode r9 r10 r11 r12 r13 r14 r15 r16 r17 r18) := by
  row_roster (compile Row (branchAt opcode) combine 9 r9
    [r10,r11,r12,r13,r14,r15,r16,r17,r18] j lo hi) <;> assumption

/-- A second exact historical dispatcher shape (four quantifier rows
of StockSponsorPRADelayedAfterWitness.quantified). Its actual scoped
row relation, four local guard/eigen laws and branch law are parameters. -/
theorem quantified (opcode : PR 1) (Row : Nat → PR 3 → Prop)
    (combine : BranchLaw Row (branchAt opcode))
    (r19 r20 r21 r22 : PR 3) (h19 : Row 19 r19) (h20 : Row 20 r20)
    (h21 : Row 21 r21) (h22 : Row 22 r22)
    (j : Nat) (lo : 19 ≤ j) (hi : j < 23) :
    Row j (branchAt opcode 20 r19 (branchAt opcode 21 r20 (branchAt opcode 22 r21 r22))) := by
  row_roster (compile Row (branchAt opcode) combine 19 r19 [r20,r21,r22] j lo hi) <;> assumption

/-- The roster cannot be accepted with even one missing local row law. -/
theorem rejectMissing14 (r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 : PR 3) :
    ¬ Checked (fun j (_ : PR 3) => j ≠ 14)
      (entries 9 [r9,r10,r11,r12,r13,r14,r15,r16,r17,r18]) := by
  intro h
  exact h.get (14,r14) (by simp [entries]) rfl

/-- An executable canary selecting each index by the actual PR3 evaluator.
The opcode is the identity on slot zero; each row returns its own tag. -/
def canary : PR 3 :=
  dispatch (branchAt (.proj 0)) 9 (constant 9)
    [constant 10,constant 11,constant 12,constant 13,constant 14,
     constant 15,constant 16,constant 17,constant 18]

/-- Uses all ten branch outputs, including the final fallback. -/
theorem canaryExact (j : Nat) (lo : 9 ≤ j) (hi : j < 19) :
    canary.eval (fun _ => j) = j := by
  let Row : Nat → PR 3 → Prop := fun i p => p.eval (fun _ => i) = i
  have law : BranchLaw Row (branchAt (.proj 0)) := by
    intro i k yes no low high
    change (ltIf (one (.proj 0) (.proj 0)) (constant i) yes no).eval (fun _ => k) = k
    rw [Aperture.Code.runLt,Aperture.Code.runOne,Aperture.Code.runConstant]
    change (if k < i then yes.eval (fun _ => k) else no.eval (fun _ => k)) = k
    split
    · rename_i h; exact low h
    · rename_i h; exact high (Nat.le_of_not_lt h)
  row_roster (compile Row (branchAt (.proj 0)) law 9 (constant 9)
    [constant 10,constant 11,constant 12,constant 13,constant 14,
     constant 15,constant 16,constant 17,constant 18] j lo hi) <;> exact Aperture.Code.runConstant _ _

#print axioms compile
#print axioms originalProgram
#print axioms originalEntries
#print axioms logical
#print axioms quantified
#print axioms rejectMissing14
#print axioms canaryExact
end PRALogic.Tests.RowRoster
