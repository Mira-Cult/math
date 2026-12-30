import OriginalSeedRecoder.Transport.PrinterSummary

/-! Verify stack independence by quantifier-free failure selection.
    The induction instance contains BOTH the task and the surrounding
    stack. At a right child the continuation remembers the left answer.
    No induction over all parameters or external recursion on M occurs. -/
namespace Aperture.PRA.Finite.Printer
open Bridge Code
open Graded.PrimitiveDescent
open Graded.PrimitiveDescent.Walk
variable {M : Type} [Ops M] [Model M]

variable (K : Kit)

def Checks (i s : M) := timeN K i ≤ₚ quadruple (F i) ∧
  Call K.walk i (timeN K i) (answer K i) s

def nextA (u : M) := pairN (childA K (F u)) (consN (firstRet (F u)) (G u))
def nextB (u : M) := pairN (childB K (F u))
  (consN (lastRet (F u) (answer K (childA K (F u)))) (G u))

def testCheck : Test (M:=M) fun u => Checks K (F u) (G u) := by
  unfold Checks Call timeN answer totalN quadruple ret PRA.run
  cert_matrix

def leftTerm : Num (M:=M) (nextA K) := by
  unfold nextA childA blockN firstRet
  cert_matrix

def rightTerm : Num (M:=M) (nextB K) := by
  unfold nextB childA childB blockN lastRet answer totalN
  cert_matrix

def weightTerm : Num (M:=M) fun u => rankN (F u) := by
  unfold rankN tagN
  cert_matrix

theorem step (i s : M)
    (left : rankN (childA K i) <ₚ rankN i →
      Checks K (childA K i) (consN (firstRet i) s))
    (right : rankN (childB K i) <ₚ rankN i →
      Checks K (childB K i) (consN (lastRet i (answer K (childA K i))) s)) :
    Checks K i s := by
  rcases casesRule (tagN i) with h|h
  · rw [Checks,timeN,answer,skipEq K h,fstPair,sndPair]
    refine ⟨leZ _,leaf ?_⟩
    rw [enter,h]
  obtain ⟨a,b⟩ := drops K i (nonzero h)
  obtain ⟨l,t⟩ := left a
  obtain ⟨r,v⟩ := right b
  have bound := slack (size K i (nonzero h)) l r
  rcases casesTwice (tagN i) with h'|h'
  · rw [Checks,timeN,answer,singleEq K h h',fstPair,sndPair]
    refine ⟨leTrans (leParts _ _) bound,single ?_ t ?_⟩
    · rw [enter,h]
    · rw [again,h']
  · rw [Checks,timeN,answer,doubleEq K h h',fstPair,sndPair]
    refine ⟨bound,double ?_ t ?_ v (finishB _ _ _ _)⟩
    · rw [enter,h]
    · rw [again,h']

theorem every (i s : M) : Checks K i s := by
  let D := testCheck (M:=M) K
  let A := leftTerm (M:=M) K
  let B := rightTerm (M:=M) K
  let W := weightTerm (M:=M)
  have enough : ∀ u : M, at1 D.code u = O := by
    apply treeInduction W.code D.code [A.code,B.code]
    intro u ih
    rw [D.eval]
    have x := ih A.code (by simp)
    have y := ih B.code (by simp)
    rw [A.eval,W.eval,W.eval,D.eval,nextA,fstPair,sndPair] at x
    rw [B.eval,W.eval,W.eval,D.eval,nextB,fstPair,sndPair] at y
    exact step _ _ _ x y
  have j := (D.eval _).mp (enough (pairN i s))
  rw [fstPair,sndPair] at j
  exact j

theorem visitEq (p e : M) : visit K p e = answer K (pairN p e) := by
  obtain ⟨b,h⟩ := every K (pairN p e) Z
  rw [fstPair] at b
  exact complete h b

#print axioms every
#print axioms visitEq
end Aperture.PRA.Finite.Printer