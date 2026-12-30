import NativeSourceRelPRCore

namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

def dbl (x : X) := x ⊕ₚ x
def parity (x : X) := at1 parityPR x
def half (x : X) := at1 halfPR x

theorem parityZero : parity (Z:X) = Z := by
  unfold parity at1 parityPR
  rw [Equations.recZ,Equations.zero]

theorem parityNext (x : X) :
    parity (S x) = cond (parity x) O Z := by
  unfold parity at1 parityPR
  rw [Equations.recS,chooseE,Equations.proj,incE,Equations.zero]
  rfl

theorem halfZero : half (Z:X) = Z := by
  unfold half at1 halfPR
  rw [Equations.recZ,Equations.zero]

theorem halfNext (x : X) :
    half (S x) = half x ⊕ₚ parity x := by
  unfold half at1 halfPR
  rw [Equations.recS,addE,oneE]
  simp only [Equations.proj,Aperture.PRA.push,Fin.cases_zero]
  rfl

theorem doubleNext (x : X) : dbl (S x) = S (S (dbl x)) := by
  unfold dbl
  rw [addS,addSucc]

theorem parityEven (x : X) : parity (dbl x) = Z := by
  refine Model.induction (fun x => parity (dbl x) = Z)
    (by unfold parity dbl; pra_matrix) ?_ ?_ x
  · rw [dbl,addZ,parityZero]
  · intro i ih
    rw [doubleNext,parityNext,parityNext,ih,condZ]
    exact condS _ _ _

theorem parityOdd (x : X) : parity (S (dbl x)) = O := by
  rw [parityNext,parityEven,condZ]

theorem halfEven (x : X) : half (dbl x) = x := by
  refine Model.induction (fun x => half (dbl x) = x)
    (by unfold half dbl; pra_matrix) ?_ ?_ x
  · rw [dbl,addZ,halfZero]
  · intro i ih
    rw [doubleNext,halfNext,halfNext,ih,parityEven,parityOdd,addZ]
    unfold O
    rw [addS,addZ]

theorem halfOdd (x : X) : half (S (dbl x)) = x := by
  rw [halfNext,halfEven,parityEven,addZ]

def forkN (a b : X) := at2 forkPR a b

theorem forkN_eq (a b : X) : forkN a b = S (dbl (pairN b a)) := by
  unfold forkN at2 forkPR
  rw [incE,oneE]
  -- the inner nativePairPR has swapped arguments
  unfold nativePairPR
  rw [pairE]
  show S (at1 atomPR (pairN _ _)) = _
  unfold atomPR at1 dbl
  rw [addE,Equations.proj,Equations.proj]
  simp only [Equations.proj,Aperture.PRA.push,Fin.cases_zero]
  rfl

theorem leftFork (a b : X) : l (forkN a b) = a := by
  rw [forkN_eq]
  unfold l at1 leftPR
  rw [oneE]
  change Aperture.PRA.G (half (S (dbl (pairN b a)))) = a
  rw [halfOdd,sndPair]

theorem rightFork (a b : X) : r (forkN a b) = b := by
  rw [forkN_eq]
  unfold r at1 rightPR
  rw [oneE]
  change F (half (S (dbl (pairN b a)))) = b
  rw [halfOdd,fstPair]

def tagN (x : X) := at1 (tagPR (.proj 0)) x

theorem tagN_eq (x : X) :
    tagN x = half (cond (parity (r x)) (r x) (r (r x))) := by
  unfold tagN tagPR at1
  simp only [oneE,Equations.proj,chooseE]
  rfl

theorem unaryTag (a k : X) : tagN (forkN a (dbl k)) = k := by
  rw [tagN_eq,rightFork,parityEven,condZ,halfEven]

theorem binaryTag (a b k : X) : tagN (forkN a (forkN b (dbl k))) = k := by
  rw [tagN_eq,rightFork]
  have hp : parity (forkN b (dbl k)) = O := by rw [forkN_eq,parityOdd]
  rw [hp,show (O:X)=S Z from rfl,condS,rightFork,halfEven]

#print axioms parityEven
#print axioms halfEven
#print axioms leftFork
#print axioms binaryTag
end NativeLongAsk.FinitePlan.Numeric
