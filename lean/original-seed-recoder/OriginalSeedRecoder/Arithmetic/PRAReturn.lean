import OriginalSeedRecoder.Arithmetic.PRALocal

/-!
Every public dispatch leaf produces a successor, even the branch returning
the blocked state. This statement concerns exactly one transition. It
neither implies that the successor is active nor that a run is infinite.
-/
namespace Aperture.PRA.Returns
open Bridge Graded.Wide
open Code (E chooseZero eqIf ltIf left right)
open Graded.Code (ret block readPool guardedCall closureCall transportCode)
variable {M : Type} [Ops M] [Model M] (s : M)

def Positive (x : E) := at1 x s ≠ Z

theorem goodRet (x k : E) : Positive s (ret x k) := by
  unfold Positive at1 ret
  rw [incE]; exact Equations.nz _

theorem goodBlock : Positive s block := by
  unfold Positive at1 block
  rw [constE]; exact Equations.nz _

theorem goodIf (a b c : E) (hb : Positive s b) (hc : Positive s c) :
    Positive s (chooseZero a b c) := by
  unfold Positive at1
  rw [chooseE]
  cases casesZS (eval a (push s Fin.elim0)) with
  | inl h => rw [h,condZ]; exact hb
  | inr h => obtain ⟨_,h⟩ := h; rw [h,condS]; exact hc

theorem goodEq (a b c d : E) (hc : Positive s c) (hd : Positive s d) :
    Positive s (eqIf a b c d) := goodIf s _ _ _ hc hd

theorem goodLt (a b c d : E) (hc : Positive s c) (hd : Positive s d) :
    Positive s (ltIf a b c d) := goodIf s _ _ _ hd hc

macro "pra_return" : tactic =>
  `(tactic| repeat' first
      | with_reducible apply goodRet | with_reducible apply goodBlock | with_reducible apply goodEq | with_reducible apply goodLt | with_reducible apply goodIf)

theorem goodBuild (d x k a p l : E) : Positive s (buildCode d x k a p l) := by
  unfold buildCode readPool; pra_return

theorem goodCall (d x k f : E) : Positive s (callCode d x k f) := by
  unfold callCode guardedCall closureCall arrowCall; pra_return

theorem goodOpening (d x k : E) : Positive s (openingCode d x k) := by
  unfold openingCode; pra_return

theorem goodObserve (d x k : E) : Positive s (observeCode d x k) := by
  unfold observeCode; pra_return

theorem goodHit (d c x k z r : E) : Positive s (hitCode d c x k z r) := by
  unfold hitCode receive send keepPayload; pra_return

theorem goodWire (g d x k w z r a : E) : Positive s (Dynamic.wireCode g d x k w z r a) := by
  unfold Dynamic.wireCode
  repeat' first | with_reducible apply goodHit | with_reducible apply goodRet | with_reducible apply goodEq | with_reducible apply goodIf

theorem goodDispatch (g d x k op a : E) : Positive s (Dynamic.dispatch g d x k op a) := by
  unfold Dynamic.dispatch
  repeat' first
    | with_reducible apply goodBuild | with_reducible apply goodCall | with_reducible apply goodOpening | with_reducible apply goodObserve
    | with_reducible apply goodWire | with_reducible apply goodRet | with_reducible apply goodEq | with_reducible apply goodIf
    | unfold launchCode | unfold continueCode | unfold openCode | unfold transportCode
    | unfold loopCode | unfold askCode

theorem active {g d q : M} (a : M) (live : G q ≠ Z) :
    at1 Dynamic.machine (pairN (pairN (pairN g d) q) a) ≠ Z := by
  unfold at1 Dynamic.machine
  rw [chooseE,condNZ]
  · exact goodDispatch _ _ _ _ _ _ _
  · simp only [left,right,pra_eval]; exact live

theorem kernel {g d q : M} (a : M) (live : G q ≠ Z) :
    at2 Dynamic.kernel (pairN (pairN g d) q) a =
      S (pairN (pairN g d) (P (at1 Dynamic.machine (pairN (pairN (pairN g d) q) a)))) := by
  unfold at2 Dynamic.kernel
  rw [oneE,pairE,Equations.proj,Equations.proj]
  change at1 (carry _ _) (pairN (pairN (pairN g d) q) a) = _
  unfold at1 carry
  rw [chooseE,condNZ]
  · simp only [left,pra_eval]
  · exact active a live

#print axioms goodDispatch
#print axioms kernel
end Aperture.PRA.Returns
