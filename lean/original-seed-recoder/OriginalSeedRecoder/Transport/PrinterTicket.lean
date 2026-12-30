import OriginalSeedRecoder.Transport.PrinterProtocol

/-! Literal private ticket at any padding depth. Recursive ticket ages
    follow the parent age, not the natural height of the child program. -/
namespace Aperture.PRA.Finite.Printer
open Bridge Code
open Graded.PrimitiveDescent
open Graded.PrimitiveDescent.Walk
variable {M : Type} [Ops M] [Model M]

open Exec (eqv eqvE eqvHit eqvMiss less lessE small large ltLit leOrLt litInjective)


theorem startReg (d n p : M) :
    at1 progs.w.enter (regN d n p) =
      cond (tagP p) (ret (pairN n (G (G p))))
        (eqv (tagP p) (lit 2)
          (req (regN d (P n) (F (bodyP p))) (boxP O n (regN d (P n) (G (bodyP p)))))
          (eqv (tagP p) (lit 3)
            (req (regN d (P n) (F (bodyP p))) (boxP (lit 3) n (cardN d (G (bodyP p)))))
            (req (regN d (P n) (bodyP p)) (boxP Z n (tagP p))))) := by
  simp only [startP,regN,fstPair,sndPair]

theorem ticket0 (d n p : M) (h : tagP p = Z) : ticketN d n p = pairN n (G (G p)) := by
  rw [←outputP]
  apply Schema.output0
  rw [startReg,h,condZ]

theorem ticket1 (d n p : M) (h : tagP p ≠ Z) (a : tagP p ≠ lit 2) (b : tagP p ≠ lit 3) :
    ticketN d n p = pairN n (pairN (tagP p) (ticketN d (P n) (bodyP p))) := by
  rw [←outputP]
  refine Schema.output1 _ validP (j:=regN d (P n) (bodyP p)) (k:=boxP Z n (tagP p)) ?_ ?_ ?_ ?_
  · rw [syntaxReg,show progs.geometry = progProfile from rfl,progArity,condNZ h,eqvMiss _ _ a]
  · rw [startReg,condNZ h,eqvMiss _ _ a,eqvMiss _ _ b]
  · rw [syntaxReg,syntaxReg,show progs.geometry = progProfile from rfl,progLeft,eqvMiss _ _ a,eqvMiss _ _ b]
  · rw [outputP,stopP]

theorem ticket2 (d n p : M) (h : tagP p = lit 2) :
    ticketN d n p = pairN n (pairN (lit 2)
      (pairN (ticketN d (P n) (F (bodyP p))) (ticketN d (P n) (G (bodyP p))))) := by
  have e : tagP p ≠ Z := h.symm ▸ twoPositive
  rw [←outputP]
  refine Schema.output2 _ validP (j:=regN d (P n) (F (bodyP p)))
    (k:=boxP O n (regN d (P n) (G (bodyP p)))) (a:=regN d (P n) (G (bodyP p)))
    (b:=boxP (lit 2) n (ticketN d (P n) (F (bodyP p)))) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [syntaxReg,show progs.geometry = progProfile from rfl,progArity,condNZ e,eqvHit _ _ h]
    exact twoPositive
  · rw [syntaxReg,show progs.geometry = progProfile from rfl,progArity,condNZ e,eqvHit _ _ h]
    exact twoNotOne
  · rw [startReg,condNZ e,eqvHit _ _ h]
  · rw [syntaxReg,syntaxReg,show progs.geometry = progProfile from rfl,progLeft,eqvHit _ _ h]
  · rw [outputP,nextP]
  · rw [syntaxReg,syntaxReg,show progs.geometry = progProfile from rfl,progRight,eqvHit _ _ h]
  · rw [outputP,finalP]

theorem ticket3 (d n p : M) (h : tagP p = lit 3) :
    ticketN d n p = pairN n (pairN (lit 3)
      (pairN (ticketN d (P n) (F (bodyP p))) (cardN d (G (bodyP p))))) := by
  have e : tagP p ≠ Z := by rw [h];exact Equations.nz _
  have a : tagP p ≠ lit 2 := by rw [h];exact (ltNe (ltLit (by decide))).symm
  rw [←outputP]
  refine Schema.output1 _ validP (j:=regN d (P n) (F (bodyP p)))
    (k:=boxP (lit 3) n (cardN d (G (bodyP p)))) ?_ ?_ ?_ ?_
  · rw [syntaxReg,show progs.geometry = progProfile from rfl,progArity,condNZ e,eqvMiss _ _ a]
  · rw [startReg,condNZ e,eqvMiss _ _ a,eqvHit _ _ h]
  · rw [syntaxReg,syntaxReg,show progs.geometry = progProfile from rfl,progLeft,eqvMiss _ _ a,eqvHit _ _ h]
  · rw [outputP,sealPBack]

theorem ticketHeight (d n p : M) : F (ticketN d n p) = n := by
  by_cases h : tagP p = Z
  · rw [ticket0 _ _ _ h,fstPair]
  by_cases a : tagP p = lit 2
  · rw [ticket2 _ _ _ a,fstPair]
  by_cases b : tagP p = lit 3
  · rw [ticket3 _ _ _ b,fstPair]
  · rw [ticket1 _ _ _ h a b,fstPair]

#print axioms ticketHeight
end Aperture.PRA.Finite.Printer