import OriginalSeedRecoder.Transport.PrinterFormula

/-! Literal program and wire constructors in an arbitrary arithmetic
    model. These are the internal annotated terms before ticket printing. -/
namespace Aperture.PRA.Finite.Printer
open Bridge Code
open Graded.PrimitiveDescent
open Graded.PrimitiveDescent.Walk
variable {M : Type} [Ops M] [Model M]

open Exec (eqv eqvE eqvHit eqvMiss less lessE small large ltLit leOrLt litInjective)


theorem maxLeft (a b : M) : a ≤ₚ maximumN a b := by
  rcases leOrLt b a with h|h
  · rw [maximumN,show b ⊖ₚ a = Z from h,condZ];exact leR _
  · rw [maximumN,ltDiff h,condS];exact leTrans (leStep _) h
theorem maxRight (a b : M) : b ≤ₚ maximumN a b := by
  rcases leOrLt b a with h|h
  · rw [maximumN,show b ⊖ₚ a = Z from h,condZ];exact h
  · rw [maximumN,ltDiff h,condS];exact leR _
theorem maxBound {a b d : M} (l : a ≤ₚ d) (r : b ≤ₚ d) : maximumN a b ≤ₚ d := by
  rcases leOrLt b a with h|h
  · rw [maximumN,show b ⊖ₚ a = Z from h,condZ];exact l
  · rw [maximumN,ltDiff h,condS];exact r

def pw (x : M) := F (G x)
def blankN : M := Z
def hitN (c : M) := pairN Z (pairN O c)
def arrN (x y : M) := pairN (S (maximumN (F x) (F y))) (pairN (lit 2) (pairN x y))
def boxN (x : M) := pairN (S (F x)) (pairN (lit 3) x)
def varN (i : M) := pairN Z (pairN Z (pairN Z i))
def bindN (x : M) := pairN (S (F x)) (pairN (pw x) (pairN O x))
def feedN (x y : M) := pairN (S (maximumN (F x) (F y)))
  (pairN (maximumN (pw x) (pw y)) (pairN (lit 2) (pairN x y)))
def sealN (x w : M) := pairN (S (F x)) (pairN (maximumN (pw x) (F w)) (pairN (lit 3) (pairN x w)))
def replayN (x : M) := pairN (S (F x)) (pairN (pw x) (pairN (lit 4) x))

theorem widthBound (g p : M) :
    reserveN p ≤ₚ widthN g p ∧ pw (bodyN g p) ≤ₚ widthN g p ∧ lit 16 ≤ₚ widthN g p :=
  ⟨maxLeft ..,maxRight ..,leTrans (leParts' _ _) (maxLeft ..)⟩

theorem pairZero : pairN (Z:M) Z = Z := by rw [pairN,addZ,addZ,triZ]
theorem blankPair : (blankN : M) = pairN Z (pairN Z Z) := by rw [pairZero,pairZero];rfl

@[pra_eval] theorem blankE  (a : Fin 1 → M) :
    eval Walk.blank a = blankN := by
  simp only [Walk.blank,blankN,pra_eval] <;> rfl
@[pra_eval] theorem hitE (x : E) (a : Fin 1 → M) :
    eval (Walk.hit x) a = hitN (eval x a) := by
  simp only [Walk.hit,hitN,pra_eval] <;> rfl
@[pra_eval] theorem arrE (x y : E) (a : Fin 1 → M) :
    eval (Walk.arr x y) a = arrN (eval x a) (eval y a) := by
  simp only [Walk.arr,arrN,pra_eval] <;> rfl
@[pra_eval] theorem boxE (x : E) (a : Fin 1 → M) :
    eval (Walk.box x) a = boxN (eval x a) := by
  simp only [Walk.box,boxN,pra_eval] <;> rfl
@[pra_eval] theorem variE (x : E) (a : Fin 1 → M) :
    eval (Walk.vari x) a = varN (eval x a) := by
  simp only [Walk.vari,varN,pra_eval] <;> rfl
@[pra_eval] theorem bindE (x : E) (a : Fin 1 → M) :
    eval (Walk.bind x) a = bindN (eval x a) := by
  simp only [Walk.bind,bindN,pw,pra_eval] <;> rfl
@[pra_eval] theorem feedE (x y : E) (a : Fin 1 → M) :
    eval (Walk.feed x y) a = feedN (eval x a) (eval y a) := by
  simp only [Walk.feed,feedN,pw,pra_eval] <;> rfl
@[pra_eval] theorem sealPE (x y : E) (a : Fin 1 → M) :
    eval (Walk.sealP x y) a = sealN (eval x a) (eval y a) := by
  simp only [Walk.sealP,sealN,pw,pra_eval] <;> rfl
@[pra_eval] theorem replayE (x : E) (a : Fin 1 → M) :
    eval (Walk.replay x) a = replayN (eval x a) := by
  simp only [Walk.replay,replayN,pw,pra_eval] <;> rfl

#print axioms widthBound
end Aperture.PRA.Finite.Printer