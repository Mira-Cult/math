import OriginalSeedRecoder.Transport.PrinterCard

/-! The first card field is its printed width even on a syntactically
    malformed input. No assumption about a well-founded model is used. -/
namespace Aperture.PRA.Finite.Printer
open Bridge Code
open Graded.PrimitiveDescent
open Graded.PrimitiveDescent.Walk
variable {M : Type} [Ops M] [Model M]

open Exec (eqv eqvE eqvHit eqvMiss less lessE small large ltLit leOrLt litInjective)


theorem cardHeight (d w : M) : F (cardN d w) = d := by
  rcases leOrLt (lit 2) (F (G w)) with h|h
  · by_cases a : F (G w) = lit 2
    · have e : wires.output (pairN d w) = pairN d (pairN (lit 2)
          (pairN (cardN (P d) (F (G (G w)))) (cardN (P d) (G (G (G w)))))) := by
        refine Schema.output2 _ validW (j:=pairN (P d) (F (G (G w))))
          (k:=pairN O (pairN d (G (G (G w))))) (a:=pairN (P d) (G (G (G w))))
          (b:=pairN (lit 2) (pairN d (cardN (P d) (F (G (G w)))))) ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [syntaxW,sndPair,show wires.geometry = wireProfile from rfl,wireArity,large h,eqvHit _ _ a]
          exact twoPositive
        · rw [syntaxW,sndPair,show wires.geometry = wireProfile from rfl,wireArity,large h,eqvHit _ _ a]
          exact twoNotOne
        · simp only [startW,fstPair,sndPair,large h,eqvHit _ _ a]
        · rw [syntaxW,syntaxW,sndPair,sndPair,show wires.geometry = wireProfile from rfl,wireLeft,eqvHit _ _ a]
        · rw [outputW,nextW]
        · rw [syntaxW,syntaxW,sndPair,sndPair,show wires.geometry = wireProfile from rfl,wireRight,eqvHit _ _ a]
        · rw [outputW,finalW]
      rw [←outputW,e,fstPair]
    · have e : wires.output (pairN d w) = pairN d (pairN (lit 3) (cardN (P d) (G (G w)))) := by
        refine Schema.output1 _ validW (j:=pairN (P d) (G (G w))) (k:=pairN Z d) ?_ ?_ ?_ ?_
        · rw [syntaxW,sndPair,show wires.geometry = wireProfile from rfl,wireArity,large h,eqvMiss _ _ a]
        · simp only [startW,fstPair,sndPair,large h,eqvMiss _ _ a]
        · rw [syntaxW,syntaxW,sndPair,sndPair,show wires.geometry = wireProfile from rfl,wireLeft,eqvMiss _ _ a]
        · rw [outputW,boxW]
      rw [←outputW,e,fstPair]
  · rw [cardLeaf _ _ h,fstPair]

#print axioms cardHeight
end Aperture.PRA.Finite.Printer