import OriginalSeedRecoder.Transport.ReviewContext

/-! The two variable introductions commute on accepted contexts.
    The width bounds in bumpComm matter: update at an out-of-range
    position can change a raw list rather than preserving it. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open Rows (width widthCons widthNil)

def Swap (l i j : M) := i <ₚ width l → j <ₚ width l →
    bump i (bump j l) = bump j (bump i l)
def swapTest : Test (M:=M) fun u => Swap (F u) (F (G u)) (G (G u)) :=
  let x := (Num.arg (M:=M)).fst
  let i := Num.arg.snd.fst
  let j := Num.arg.snd.snd
  (Test.lt i (widthT x)).imp ((Test.lt j (widthT x)).imp
    (Test.eq (bumpT i (bumpT j x)) (bumpT j (bumpT i x))))

theorem bumpComm (l i j : M) : Swap l i j := by
  have t := byLists (fun l e : M => Swap l (F e) (G e))
    swapTest (fun _ e => pairN (P (F e)) (P (G e)))
    (Num.arg.snd.fst.predecessor.pairCode Num.arg.snd.snd.predecessor)
    (by intro e;unfold Swap;rw [widthNil];intro h;exact (noSuccZ _ h).elim)
    (by
      intro x l e h;rw [fstPair,sndPair] at h
      unfold Swap at *
      rw [widthCons]
      intro hi hj
      rcases peel (F e) with a|⟨p,a⟩ <;> rcases peel (G e) with b|⟨q,b⟩
      · rw [a,b]
      · rw [a,b,bumpS,bumpZ,bumpZ,bumpS]
      · rw [a,b,bumpS,bumpZ,bumpZ,bumpS]
      · rw [a] at hi;rw [b] at hj;rw [a,b,predS,predS] at h
        rw [a,b,bumpS,bumpS,bumpS,bumpS,h (lePred hi) (lePred hj)])
    l (pairN i j)
  rw [fstPair,sndPair] at t
  exact t

theorem pushSkip {c s : M} (h : F c ≤ₚ s) : pushM c s = c := by
  rw [pushM,Exec.large h,pair_decode]

theorem pushComm {c : M} (h : ContextOK c) (i j : M) :
    pushM (pushM c i) j = pushM (pushM c j) i := by
  rcases Exec.leOrLt (F c) i with a|a
  · rw [pushSkip a,pushSkip (c:=pushM c j) (s:=i) (by rw [ctxWidth];exact a)]
  rcases Exec.leOrLt (F c) j with b|b
  · rw [pushSkip b,pushSkip (c:=pushM c i) (s:=j) (by rw [ctxWidth];exact b)]
  have u : j <ₚ F (pushM c i) := by rw [ctxWidth];exact b
  have v : i <ₚ F (pushM c j) := by rw [ctxWidth];exact a
  rw [ctxPush _ _ u,ctxPush _ _ v,ctxPush _ _ a,ctxPush _ _ b,fstPair,sndPair,fstPair,sndPair]
  exact congrArg (pairN _) (bumpComm _ _ _ (by rw [h];exact b) (by rw [h];exact a))

#print axioms pushComm
end Aperture.PRA.Finite.Checker
