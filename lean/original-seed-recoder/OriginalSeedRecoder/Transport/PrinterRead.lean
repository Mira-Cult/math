import OriginalSeedRecoder.Transport.PrinterDiagram

/-! Public interface for formula input traversals. -/
namespace Aperture.PRA.Finite.Printer
open Bridge Code
open Graded.PrimitiveDescent
open Graded.PrimitiveDescent.Walk
variable {M : Type} [Ops M] [Model M]

open Exec (eqv eqvE eqvHit eqvMiss less lessE small large ltLit leOrLt litInjective)

variable (D : Diagram)

def readN (a f : M) := result D.walk (quadruple f) (pairN f a)

@[pra_eval] theorem readE (a f : E) (s : Fin 1 → M) :
    eval (D.read a f) s = readN D (eval a s) (eval f s) := by
  simp only [Diagram.read,readN,pra_eval]

theorem readOutput (f a : M) : (dia D).output (pairN f a) = readN D a f := by
  rw [Schema.output,syntaxD,fstPair];rfl

theorem readLeaf {t : M} (h : t <ₚ lit 3) (a d : M) :
    readN D a (pairN t d) = at1 D.atom (pairN (pairN t d) a) := by
  rw [←readOutput]
  apply Schema.output0
  simp only [startD,fstPair,sndPair,small h]

theorem readNeg (a d : M) :
    readN D a (pairN (lit 3) d) = closeD D (lit 3) Z (readN D a d) := by
  rw [←readOutput]
  refine Schema.output1 _ (validD D) (j:=pairN d a) (k:=frameD (lit 3) Z) ?_ ?_ ?_ ?_
  · simp only [syntaxD,fstPair,show (dia D).geometry = fmProfile from rfl,fmArity,
      large (leR _),eqvHit _ _ rfl]
  · simp only [startD,fstPair,sndPair,large (leR _),eqvHit _ _ rfl]
  · simp only [syntaxD,fstPair,sndPair,show (dia D).geometry = fmProfile from rfl,
      fmLeft,eqvHit _ _ rfl]
  · rw [readOutput,stopD]

theorem readPair {t : M} (lo : lit 3 <ₚ t) (hi : t <ₚ lit 7) (a d : M) :
    readN D a (pairN t d) = closeD D t (readN D a (F d)) (readN D a (G d)) := by
  have k := leTrans (leStep _) lo
  have n := (ltNe lo).symm
  rw [←readOutput]
  refine Schema.output2 _ (validD D) (j:=pairN (F d) a)
    (k:=pairN O (pairN t (pairN (G d) a))) (a:=pairN (G d) a)
    (b:=frameD t (readN D a (F d))) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [syntaxD,fstPair,show (dia D).geometry = fmProfile from rfl,
      fmArity,large k,eqvMiss _ _ n,small hi];exact twoPositive
  · simp only [syntaxD,fstPair,show (dia D).geometry = fmProfile from rfl,
      fmArity,large k,eqvMiss _ _ n,small hi];exact twoNotOne
  · simp only [startD,fstPair,sndPair,large k,eqvMiss _ _ n,small hi]
  · simp only [syntaxD,fstPair,sndPair,show (dia D).geometry = fmProfile from rfl,
      fmLeft,eqvMiss _ _ n,small hi]
  · rw [readOutput,nextD]
  · simp only [syntaxD,fstPair,sndPair,show (dia D).geometry = fmProfile from rfl,
      fmRight,eqvMiss _ _ n,small hi]
  · rw [readOutput,stopD]

theorem readQuant {t : M} (h : lit 7 ≤ₚ t) (a d : M) :
    readN D a (pairN t d) = closeD D t (F d) (readN D (shiftD D (F d) a) (G d)) := by
  have lo : lit 3 <ₚ t := leTrans (ltLit (show 3 < 7 by decide)) h
  have k := leTrans (leStep _) lo
  have n := (ltNe lo).symm
  rw [←readOutput]
  refine Schema.output1 _ (validD D) (j:=pairN (G d) (shiftD D (F d) a))
    (k:=frameD t (F d)) ?_ ?_ ?_ ?_
  · simp only [syntaxD,fstPair,show (dia D).geometry = fmProfile from rfl,
      fmArity,large k,eqvMiss _ _ n,large h]
  · simp only [startD,fstPair,sndPair,large k,eqvMiss _ _ n,large h]
  · simp only [syntaxD,fstPair,sndPair,show (dia D).geometry = fmProfile from rfl,
      fmLeft,eqvMiss _ _ n,large h]
  · rw [readOutput,stopD]

#print axioms readLeaf
#print axioms readNeg
#print axioms readPair
#print axioms readQuant
end Aperture.PRA.Finite.Printer