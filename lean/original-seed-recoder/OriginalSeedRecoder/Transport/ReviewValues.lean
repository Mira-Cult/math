import OriginalSeedRecoder.Transport.ReviewTags
import OriginalSeedRecoder.Transport.PrinterRead

/-! Numerical operations appearing in the local rules. These are all
    evaluations of fixed PR expressions; no decoding as external trees. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk

def guardM (a b : M) := PRA.cond a Z b
def sameM (a b x : M) := Exec.eqv a b x Z
def atM (a b : M) := Exec.less a b O Z
def L (x : M) := F (P x)
def R (x : M) := G (P x)
def output (l r : M) := S (pairN l r)
def bin (i : Nat) (x y : M) := pairN (lit i) (pairN x y)
def updateM (m i x : M) := result focusMachine (quadruple i) (pairN m (pairN i x))
def depth (c s : M) := Exec.getAt (G c) s
def pushM (c s : M) :=
  pairN (F c) (Exec.less s (F c)
    (updateM (S (S (depth c s))) s (updateM Z s (G c))) (G c))
def listM (f : Q.ListFold) (l a : M) := result f.machine (quadruple l) (pairN l a)
def numM (f : Q.NumFold) (a x : M) := result f.walk (quadruple x) (pairN x a)
def wfM (c x : M) := G (readN Q.wfF c x)
def liftM (s k x : M) := readN Q.liftF (pairN s k) x
def substM (s k w x : M) := readN Q.substF (pairN s (pairN k w)) x
def hasM (c s x : M) := guardM
  (PRA.cond (F x) (numM Q.wfN c (G x))
    (guardM (atM (F x) (F c)) (atM (G x) (depth c (F x))))) (sameM (F x) s O)
def move (s x : M) := listM Q.liftAll x s
def clear (c x : M) := listM Q.allWf x c
def count (x : M) := listM Q.size x Z
def insertM (i y l : M) := updateM (S y) i l

variable (c x y v a b k d s w : E) (m : Fin 1 → M)
@[pra_eval] theorem failE : eval Q.fail m = Z := constE _ _
@[pra_eval] theorem guardE : eval (Q.g x y) m = guardM (eval x m) (eval y m) := by
  rw [Q.g,chooseE,failE];rfl
@[pra_eval] theorem sameE : eval (Q.same x y a) m =
    sameM (eval x m) (eval y m) (eval a m) := by
  rw [Q.same,Exec.eqvE,failE];rfl
@[pra_eval] theorem andE : eval (Q.andB x y) m = guardM (eval x m) (eval y m) := by
  rw [Q.andB,Q.cond,chooseE,constE];rfl
@[pra_eval] theorem allowedE : eval (Q.allowed c s) m = atM (eval s m) (F (eval c m)) := by
  rw [Q.allowed,Q.ltB,Exec.lessE,constE,constE,leftN];rfl
@[pra_eval] theorem antE : eval (Q.ant x) m = L (eval x m) := by
  rw [Q.ant,leftN,oneE,predE];rfl
@[pra_eval] theorem sucE : eval (Q.suc x) m = R (eval x m) := by
  rw [Q.suc,rightN,oneE,predE];rfl
@[pra_eval] theorem yesE : eval (Q.yes a b) m = output (eval a m) (eval b m) := by
  rw [Q.yes,incE,pairE];rfl
@[pra_eval] theorem binaryE (i : Nat) : eval (Q.binaryFm i a b) m = bin i (eval a m) (eval b m) := by
  rw [Q.binaryFm,pairE,pairE,constE];rfl
@[pra_eval] theorem updateE : eval (update x y a) m =
    updateM (eval x m) (eval y m) (eval a m) := by
  simp only [update,updateM,pra_eval]
@[pra_eval] theorem depthE : eval (Q.depth c s) m = depth (eval c m) (eval s m) := by
  rw [Q.depth,Exec.getAtE,rightN];rfl
@[pra_eval] theorem pushE : eval (Q.push c s) m = pushM (eval c m) (eval s m) := by
  simp only [Q.push,pushM,Exec.lessE,pra_eval];rfl
@[pra_eval] theorem readListE (f : Q.ListFold) : eval (f.read x a) m =
    listM f (eval x m) (eval a m) := by
  simp only [Q.ListFold.read,listM,pra_eval]
@[pra_eval] theorem readNumE (f : Q.NumFold) : eval (f.read a x) m =
    numM f (eval a m) (eval x m) := by
  simp only [Q.NumFold.read,numM,pra_eval]
@[pra_eval] theorem wfE : eval (Q.wf c x) m = wfM (eval c m) (eval x m) := by
  rw [Q.wf,rightN,readE];rfl
@[pra_eval] theorem liftE : eval (Q.lift s k x) m =
    liftM (eval s m) (eval k m) (eval x m) := by
  rw [Q.lift,readE,pairE];rfl
@[pra_eval] theorem substE : eval (Q.subst s k w x) m =
    substM (eval s m) (eval k m) (eval w m) (eval x m) := by
  rw [Q.subst,readE,pairE,pairE];rfl
@[pra_eval] theorem hasE : eval (Q.has c s x) m = hasM (eval c m) (eval s m) (eval x m) := by
  simp only [Q.has,Q.wfT,Q.eqB,Q.ltB,Exec.eqvE,Exec.lessE,pra_eval];rfl

section
variable {u i j r l : M}

theorem guarded : guardM i j = S u ↔ i ≠ Z ∧ j = S u := by
  by_cases h : i = Z
  · rw [guardM,h,condZ];simp only [ne_eq,not_true_eq_false,false_and];exact iff_false_intro (Ne.symm (Equations.nz _))
  · rw [guardM,condNZ h,and_iff_right h]

theorem matched : sameM i j r = S u ↔ i = j ∧ r = S u := by
  by_cases h : i = j
  · rw [sameM,Exec.eqvHit _ _ h,and_iff_right h]
  · rw [sameM,Exec.eqvMiss _ _ h,iff_false_intro h,false_and]
    exact iff_false_intro (Ne.symm (Equations.nz _))

theorem andNZ : guardM i j ≠ Z ↔ i ≠ Z ∧ j ≠ Z := by
  by_cases h : i = Z
  · rw [guardM,h,condZ];simp
  · rw [guardM,condNZ h,and_iff_right h]

theorem atNZ : atM i j ≠ Z ↔ i <ₚ j := by
  rcases Exec.leOrLt j i with h|h
  · rw [atM,Exec.large h]
    exact iff_of_false (fun k => k rfl) (fun k => notLT _ (leTrans k h))
  · rw [atM,Exec.small h]
    exact iff_of_true (Equations.nz _) h

theorem placeOK : Exec.less j i Z r = S u ↔ i ≤ₚ j ∧ r = S u := by
  rcases Exec.leOrLt i j with h|h
  · rw [Exec.large h,and_iff_right h]
  · rw [Exec.small h]
    exact iff_of_false (Ne.symm (Equations.nz _)) (fun k => notLT _ (leTrans h k.1))

theorem outputOK : output i j = S u ↔ pairN i j = u := by
  exact ⟨Equations.inj _ _,congrArg S⟩

theorem outputNZ (x : M) : x ≠ Z → x = output (L x) (R x) := by
  intro h;rw [output,L,R,pair_decode,pos h]

end
#print axioms pushE
#print axioms hasE
#print axioms outputNZ
end Aperture.PRA.Finite.Checker
