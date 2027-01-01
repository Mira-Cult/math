import GradedClockArithmetic.ClosedOpening.ModelContinuation
import GradedClockArithmetic.ClosedOpening.ModelLink

/-! Exact arbitrary-cache opening actions. The stored certificate
checker does not inspect all summaries, so these proofs use the actual
raw opening dispatcher, never an equality to a canonical boxed cache. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.Physical
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Arithmetic Aperture.Graded.ArrowFloor.Model
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

theorem rawOpen (n d : Nat) (x k u a : M) :
    at2 (boardNextPR n d) (pairN x (put 4 u k)) a = opening (lit d) x k := by
  simp (config := {decide := true}) only
    [put,step,action,dispatch,fstPair,sndPair,eqvLit,ite_false,ite_true]

theorem openNumberRaw (n d : Nat) (v flag cache k u a : M) :
    at2 (boardNextPR n d) (pairN (frame 7 (pairN v flag) cache) (put 4 u k)) a =
      cond flag halt (out (protect (lit d) (frame 7 (pairN v Z))) k) := by
  rw [rawOpen]
  simp (config := {decide := true}) only
    [opening,frameTag,frameArgs,fstPair,sndPair,eqvLit,ite_true,ite_false]
  rfl

theorem openNumberPositive (n d : Nat) (v flag cache k u a : M) (h : flag ≠ Z) :
    at2 (boardNextPR n d) (pairN (frame 7 (pairN v flag) cache) (put 4 u k)) a =
      out (protect (lit d) (frame 7 (pairN v Z))) k := by
  rw [openNumberRaw,condNZ h]

theorem openNumberZero (n d : Nat) (v cache k u a : M) :
    at2 (boardNextPR n d) (pairN (frame 7 (pairN v Z) cache) (put 4 u k)) a = halt := by
  rw [openNumberRaw,condZ]

theorem openGuardRaw (n d : Nat) (height m direction f cache k u a : M) :
    at2 (boardNextPR n d)
      (pairN (frame 9 (pairN height (pairN m (pairN direction f))) cache) (put 4 u k)) a =
      cond height halt (out f (put 4 Z (put 6 (pairN (P height)
        (pairN (liftAt Z m) direction)) k))) := by
  rw [rawOpen]
  simp (config := {decide := true}) only
    [opening,frameTag,frameArgs,fstPair,sndPair,eqvLit,ite_true]
  rfl

theorem openGuardZero (n d : Nat) (m direction f cache k u a : M) :
    at2 (boardNextPR n d)
      (pairN (frame 9 (pairN Z (pairN m (pairN direction f))) cache) (put 4 u k)) a = halt := by
  rw [openGuardRaw,condZ]

theorem openGuardSucc (n d : Nat) (h m direction f cache k u a : M) :
    at2 (boardNextPR n d)
      (pairN (frame 9 (pairN (S h) (pairN m (pairN direction f))) cache) (put 4 u k)) a =
      out f (put 4 Z (put 6 (pairN h (pairN (liftAt Z m) direction)) k)) := by
  rw [openGuardRaw,condS,predS]

theorem openPairRaw (n d : Nat) (w j direction f cache k u a : M) :
    at2 (boardNextPR n d)
      (pairN (frame 6 (pairN w (pairN j (pairN direction f))) cache) (put 4 u k)) a =
      out (protect (lit d) f) (put 4 Z (put 7 (pairN w (pairN (S j) direction)) k)) := by
  rw [rawOpen]
  simp (config := {decide := true}) only
    [opening,frameTag,frameArgs,fstPair,sndPair,eqvLit,ite_true,ite_false]
  rfl

theorem openClosureRaw (n d : Nat) (q l cache k u a : M) :
    at2 (boardNextPR n d)
      (pairN (frame 4 (pairN q l) cache) (put 4 u k)) a =
      out (frame 4 (pairN q l) cache) (put 1 (pairN q (movePool (lit d) l)) k) := by
  rw [rawOpen]
  simp (config := {decide := true}) only
    [opening,frameTag,frameArgs,fstPair,sndPair,eqvLit,ite_true,ite_false]

/-- All actual function dispatch branches inspect only tag and
arguments of the called value. The current argument x is preserved. -/
theorem callCacheIrrelevant (d x k : M) (t : Nat) (data cache other : M) :
    call d x k (frame t data cache) = call d x k (frame t data other) := by
  simp only [call,frameTag,frameArgs]

#print axioms rawOpen
#print axioms openNumberRaw
#print axioms openGuardRaw
#print axioms openPairRaw
#print axioms openClosureRaw
#print axioms callCacheIrrelevant
end Aperture.Graded.Port.Numerical.Physical
