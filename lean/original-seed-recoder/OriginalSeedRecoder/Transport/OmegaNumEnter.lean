import OriginalSeedRecoder.Transport.OmegaNumberChange
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Rows
open Aperture.Graded.PrimitiveDescent
open Aperture.Graded.PrimitiveDescent.Walk (Diagram)
open Exec (ltLit small large)
open Aperture.PRA.Finite.Printer (result readN quadruple)

open Checker (nLift nSub termLift termSub underM)
def numP (s p : M) := cond s (consN (variableN Z) (ns (raising Z O) p)) (ns (raising Z O) p)
def numE (s e : M) := cond s (wkScope e) (enter e s)
def numW (s w : M) := cond s (nLift Z w) w

theorem widthP (s p : M) : width (numP s p) = underM Z (width p) s := by
  rcases casesZS s with rfl|⟨t,rfl⟩
  · rw [numP,condZ,widthCons,nsWidth,underM,eqvHit _ _ rfl]
  · rw [numP,condS,nsWidth,underM,eqvMiss _ _ (Equations.nz _).symm]
theorem termW (s w : M) : termLift s Z (pairN Z w) = pairN Z (numW s w) := by
  rcases casesZS s with rfl|⟨t,rfl⟩ <;>
    simp only [termLift,fstPair,sndPair,condZ,condS,numW]

theorem wkPre (p e : M) : wkScope (pre p e) = pre (ns (raising Z O) p) (wkScope e) := by
  simp only [wkScope,chScope,pre,fstPair,sndPair,catNs]
theorem enterPre (s p e : M) : enter (pre p e) s = pre (numP s p) (numE s e) := by
  rcases casesZS s with rfl|⟨t,rfl⟩
  · rw [enter,wkPre,numP,numE,condZ,condZ,preCons]
  · rw [enter,wkPre]; simp only [enter,numP,numE,condS,pushS,pre,fstPair,sndPair]
theorem numEPush (s e v : M) : numE s (push e Z v) = push (numE s e) Z (wk v) := by
  rcases casesZS s with rfl|⟨t,rfl⟩
  · rw [numE,numE,condZ,condZ,wkScope,chPush,chRaise];rfl
  · rw [numE,numE,condS,condS,enter,enter,wkScope,chPush,chRaise]; simp only [wkScope,pushS,pushZ,fstPair,sndPair]
theorem enterIns (s p v e : M) :
    enter (ins p v e) s = ins (numP s p) (wk v) (numE s e) := by
  rw [ins,enterPre,numEPush,ins]
theorem numUnder (s p e w : M) :
    num (pre (numP s p) (numE s e)) (numW s w) = wk (num (pre p e) w) := by
  rw [wkNum,wkPre]
  rcases casesZS s with rfl|⟨t,rfl⟩
  · have h := numLift Z (variableN Z) (pre (ns (raising Z O) p) (wkScope e)) w
    rw [insNil,preNil,widthNil] at h
    rw [numP,numE,numW,condZ,condZ,condZ,preCons,h]
  · rw [numP,numE,numW,condS,condS,condS]
    apply sameNum
    simp only [pre,enter,pushS,fstPair]

/-- Formula induction on arbitrary raw codes. Every atom exposes its
field and both terms; even unused fields of a bottom code are allowed. -/
theorem byChange (p : M → M → Prop)
    (test : Test fun u => p (F u) (G u))
    (shift : M → M → M)
    (term : Num fun u => shift (F (G (F u))) (G u))
    (bot : ∀ d e, p (pairN Z d) e)
    (atom : ∀ t s x y e, t <ₚ lit 3 → t ≠ Z → p (pairN t (pairN s (pairN x y))) e)
    (neg : ∀ d e, p d e → p (pairN (lit 3) d) e)
    (binary : ∀ t x y e, lit 3 <ₚ t → t <ₚ lit 7 → p x e → p y e → p (pairN t (pairN x y)) e)
    (quant : ∀ t s x e, lit 7 ≤ₚ t → p x (shift s e) → p (pairN t (pairN s x)) e)
    (x a : M) : p x a := by
  refine Checker.byForm p test shift term ?_ neg ?_ ?_ x a
  · intro t d a h
    by_cases e : t = Z
    · rw [e];exact bot _ _
    obtain ⟨m,x,y,rfl⟩ : ∃ m x y, d = pairN m (pairN x y) :=
      ⟨F d,F (G d),G (G d),by rw [pair_decode,pair_decode]⟩
    exact atom _ _ _ _ _ h e
  · intro t d a lo hi l r
    have g := binary _ _ _ _ lo hi l r;rw [pair_decode] at g;exact g
  · intro t d a h x
    have g := quant _ _ _ _ h x;rw [pair_decode] at g;exact g

#print axioms numUnder
#print axioms byChange
end Aperture.PRA.Finite.View
