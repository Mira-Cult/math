import OriginalSeedRecoder.Transport.PrinterSteps

/-! The stock proof grammar uses only the following numerical control:
    tags 3 through 23 use at least one premise; exactly 9,12,16,17
    use two. Splitting remains exhaustive for nonstandard inputs. -/
namespace Aperture.PRA.Finite.Printer
open Bridge Code
open Graded.PrimitiveDescent
open Graded.PrimitiveDescent.Walk
variable {M : Type} [Ops M] [Model M]

open Exec (eqv eqvE eqvHit eqvMiss less lessE)
def tagN (i : M) := F (F i)
def blockN (i : M) := G (G (F i))
def transfer (r : Nat → E) := Walk.menu (left (left arg)) r 29
def finish (K : Kit) := Walk.menu (left (left (left arg))) K.finish 29
def childA (K : Kit) (i : M) := pairN (F (blockN i)) (at1 (transfer K.first) i)
def childB (K : Kit) (i : M) := pairN (G (blockN i)) (at1 (transfer K.second) i)
def combine (K : Kit) (i a b : M) := at1 (finish K) (pairN i (pairN a b))

def branch (t u v : M) := less t (lit 3) u (less t (lit 24) v u)
def twice (t y n : M) :=
  eqv t (lit 9) y (eqv t (lit 12) y (eqv t (lit 16) y (eqv t (lit 17) y n)))
def Rule0 (t : M) := ∀ u v, branch t u v = u
def More (t : M) := ∀ u v, branch t u v = v
def One (t : M) := ∀ u v, twice t u v = v
def Two (t : M) := ∀ u v, twice t u v = u

theorem casesRule (t : M) : Rule0 t ∨ More t := by
  by_cases a : lit 3 ⊖ₚ t = Z
  · by_cases b : lit 24 ⊖ₚ t = Z
    · left;intro u v;rw [branch,less,a,condZ,less,b,condZ]
    · right;intro u v;rw [branch,less,a,condZ,less,condNZ b]
  · left;intro u v;rw [branch,less,condNZ a]

theorem casesTwice (t : M) : One t ∨ Two t := by
  by_cases a : t = lit 9
  · right;intro u v;rw [twice,eqvHit _ _ a]
  by_cases b : t = lit 12
  · right;intro u v;rw [twice,eqvMiss _ _ a,eqvHit _ _ b]
  by_cases c : t = lit 16
  · right;intro u v;rw [twice,eqvMiss _ _ a,eqvMiss _ _ b,eqvHit _ _ c]
  by_cases d : t = lit 17
  · right;intro u v;rw [twice,eqvMiss _ _ a,eqvMiss _ _ b,eqvMiss _ _ c,eqvHit _ _ d]
  · left;intro u v;rw [twice,eqvMiss _ _ a,eqvMiss _ _ b,eqvMiss _ _ c,eqvMiss _ _ d]

theorem zeroTag : Rule0 (Z : M) := by
  intro u v
  rw [branch,less,subZ]
  exact condS _ _ _

theorem nonzero {t : M} (h : More t) : t ≠ Z := by
  rintro rfl
  have e := h Z O
  rw [zeroTag] at e
  exact Equations.nz _ e.symm

def firstRet (i : M) := pairN Z i
def lastRet (i v : M) := pairN O (pairN i v)

theorem enter (K : Kit) (i : M) :
    at1 K.walk.enter i =
      branch (tagN i) (ret (combine K i Z Z)) (req (childA K i) (firstRet i)) := by
  unfold at1 Kit.walk
  simp only [pra_eval,lessE]
  rfl

theorem again (K : Kit) (i v : M) :
    at1 K.walk.back (pairN (firstRet i) v) =
      twice (tagN i) (req (childB K i) (lastRet i v)) (ret (combine K i v Z)) := by
  unfold at1 Kit.walk firstRet Walk.binary
  simp only [pra_eval,eqvE]
  rfl

theorem finishB (K : Kit) (i v w : M) :
    at1 K.walk.back (pairN (lastRet i v) w) = ret (combine K i v w) := by
  unfold at1 Kit.walk lastRet O
  simp only [pra_eval]
  rfl

#print axioms casesRule
#print axioms enter
#print axioms again
end Aperture.PRA.Finite.Printer