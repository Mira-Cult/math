import OriginalSeedRecoder.Transport.PrinterSchema

/-! Uniform four-way failure selection: the two recursive calls are
    inspected in their own continuation and in the ambient one. -/
namespace Aperture.PRA.Finite.Printer
open Bridge Code
open Graded.PrimitiveDescent
open Graded.PrimitiveDescent.Walk
variable {M : Type} [Ops M] [Model M]


namespace Schema
variable (c : Schema)

def testCheck : Test (M:=M) fun u => c.Checks (F u) (G u) := by
  unfold Checks steps Profile.time syntaxN Call output result quadruple ret PRA.run
  cert_matrix

def leftN (b : Bool) (u : M) := pairN (c.firstI (F u))
  (consN (G (c.fstCmd (F u))) (if b then G u else Z))
def rightN (b : Bool) (u : M) := pairN (c.secondI (F u))
  (consN (G (c.sndCmd (F u))) (if b then G u else Z))

def leftTerm (b : Bool) : Num (M:=M) (c.leftN b) := by
  unfold leftN firstI fstCmd
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> cert_matrix

def rightTerm (b : Bool) : Num (M:=M) (c.rightN b) := by
  unfold rightN secondI sndCmd output result syntaxN quadruple PRA.run firstI fstCmd
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> cert_matrix

def weightTerm : Num (M:=M) fun u => c.syntaxN (F u) := by
  unfold syntaxN
  cert_matrix

theorem every (ok : c.Valid M) (i s : M) : c.Checks i s := by
  let D := c.testCheck (M:=M)
  let A := c.leftTerm (M:=M) false
  let B := c.leftTerm (M:=M) true
  let C := c.rightTerm (M:=M) false
  let E := c.rightTerm (M:=M) true
  let W := c.weightTerm (M:=M)
  have enough : ∀ u : M, at1 D.code u = O := by
    apply treeInduction W.code D.code [A.code,B.code,C.code,E.code]
    intro u ih
    rw [D.eval]
    have a := ih A.code (by simp)
    have b := ih B.code (by simp)
    have d := ih C.code (by simp)
    have e := ih E.code (by simp)
    rw [A.eval,W.eval,W.eval,D.eval,leftN,fstPair,sndPair] at a
    rw [B.eval,W.eval,W.eval,D.eval,leftN,fstPair,sndPair] at b
    rw [C.eval,W.eval,W.eval,D.eval,rightN,fstPair,sndPair] at d
    rw [E.eval,W.eval,W.eval,D.eval,rightN,fstPair,sndPair] at e
    exact c.step ok _ _ (fun h => ⟨a h,b h⟩) (fun h => ⟨d h,e h⟩)
  have j := (D.eval _).mp (enough (pairN i s))
  rw [fstPair,sndPair] at j
  exact j

#print axioms every
end Schema
end Aperture.PRA.Finite.Printer