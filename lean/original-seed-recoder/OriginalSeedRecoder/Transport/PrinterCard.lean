import OriginalSeedRecoder.Transport.PrinterWire

/-! Four exact equations for stencil printing at an arbitrary width.
    They include the zero-width clipped even-malformed case. -/
namespace Aperture.PRA.Finite.Printer
open Bridge Code
open Graded.PrimitiveDescent
open Graded.PrimitiveDescent.Walk
variable {M : Type} [Ops M] [Model M]

open Exec (eqv eqvE eqvHit eqvMiss less lessE small large ltLit leOrLt litInjective)


theorem outputW (d w : M) : wires.output (pairN d w) = cardN d w := by
  rw [Schema.output,syntaxW,sndPair];rfl

theorem cardLeaf (d w : M) (h : F (G w) <ₚ lit 2) :
    cardN d w = pairN d (G w) := by
  rw [←outputW]
  apply Schema.output0
  simp only [startW,fstPair,sndPair,small h]

theorem cardBlank (d : M) : cardN d blankN = pairN d (pairN Z Z) := by
  rw [cardLeaf,blankPair,sndPair]
  rw [blankPair,sndPair,fstPair];exact ltLit (show 0 < 2 by decide)
theorem cardHit (d c : M) : cardN d (hitN c) = pairN d (pairN O c) := by
  rw [cardLeaf,hitN,sndPair]
  rw [hitN,sndPair,fstPair];exact ltLit (show 1 < 2 by decide)

theorem cardArr (d x y : M) : cardN d (arrN x y) =
    pairN d (pairN (lit 2) (pairN (cardN (P d) x) (cardN (P d) y))) := by
  rw [←outputW]
  refine Schema.output2 _ validW (j:=pairN (P d) x)
    (k:=pairN O (pairN d y)) (a:=pairN (P d) y)
    (b:=pairN (lit 2) (pairN d (cardN (P d) x))) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [syntaxW,sndPair,fstPair,arrN,show wires.geometry = wireProfile from rfl,
      wireArity,large (leR _),eqvHit _ _ rfl];exact twoPositive
  · simp only [syntaxW,sndPair,fstPair,arrN,show wires.geometry = wireProfile from rfl,
      wireArity,large (leR _),eqvHit _ _ rfl];exact twoNotOne
  · simp only [startW,fstPair,sndPair,arrN,large (leR _),eqvHit _ _ rfl]
  · simp only [syntaxW,fstPair,sndPair,arrN,show wires.geometry = wireProfile from rfl,
      wireLeft,eqvHit _ _ rfl]
  · rw [outputW,nextW]
  · simp only [syntaxW,fstPair,sndPair,arrN,show wires.geometry = wireProfile from rfl,
      wireRight,eqvHit _ _ rfl]
  · rw [outputW,finalW]

theorem cardBox (d x : M) : cardN d (boxN x) =
    pairN d (pairN (lit 3) (cardN (P d) x)) := by
  have k : (lit 2 : M) ≤ₚ lit 3 := leLiteral (by decide)
  have n : (lit 3 : M) ≠ lit 2 := fun h => by have := litInjective 3 2 h;omega
  rw [←outputW]
  refine Schema.output1 _ validW (j:=pairN (P d) x) (k:=pairN Z d) ?_ ?_ ?_ ?_
  · simp only [syntaxW,sndPair,fstPair,boxN,show wires.geometry = wireProfile from rfl,
      wireArity,large k,eqvMiss _ _ n]
  · simp only [startW,fstPair,sndPair,boxN,large k,eqvMiss _ _ n]
  · simp only [syntaxW,fstPair,sndPair,boxN,show wires.geometry = wireProfile from rfl,
      wireLeft,eqvMiss _ _ n]
  · rw [outputW,boxW]

#print axioms cardBlank
#print axioms cardHit
#print axioms cardArr
#print axioms cardBox
end Aperture.PRA.Finite.Printer