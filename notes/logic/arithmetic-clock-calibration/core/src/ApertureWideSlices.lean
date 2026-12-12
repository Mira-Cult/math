import ApertureWideLiteral
import ApertureWidePrefix

/-! A single PR insertion on the exact old codes, including invalid
ones. Unlike the promotion map, no wire digit changes here. -/
namespace Aperture.Graded.Wide
open Aperture.Batch Aperture.Bridge Aperture.KB

def seat (g d i : Nat) := encode g (row d i)

def insert : PR 3 :=
  Aperture.Code.pair (.proj 0) (Aperture.Code.two rowCode (.proj 1) (.proj 2))

theorem insertEq (g d i : Nat) :
    insert.eval (cons g (cons d (cons i Fin.elim0))) = seat g d i := by
  rw [insert,Aperture.Code.runPair,Aperture.Code.runTwo,rowRun]
  rfl

theorem gradeSlice (g i j : Nat) :
    test literal (encode g i) (encode g j) = test (program g) i j := by
  rw [literalSpec,decides]
  change (if earlier (capOmega true) (encode g i+1) (encode g j+1) then 1 else 0 : Nat) =
    if earlier (board g) i j then 1 else 0
  have h : encode g i + 1 < encode g j + 1 ↔ i < j := rowLt g i j
  have eq : earlier (capOmega true) (encode g i+1) (encode g j+1) = earlier (board g) i j := by
    simp only [earlier,unpack,decoded,capOmega,valid,board,before,h]
    simp
    rfl
  rw [eq]

theorem fullSlice (g d i j : Nat) :
    test literal (seat g d i) (seat g d j) = test (Code.program g d) i j := by
  rw [seat,seat,gradeSlice]
  simpa only [rowRun] using fixedSlice g d i j

#print axioms insertEq
#print axioms fullSlice
end Aperture.Graded.Wide
