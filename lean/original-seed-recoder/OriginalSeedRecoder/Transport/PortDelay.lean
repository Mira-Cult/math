import OriginalSeedRecoder.Transport.PortTransOps

/-! Independently computed code displacement: under an implication the right child is charged first. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk
open Exec (eqvE ltLit)
open Checker (bin)
variable (s i : M)

theorem delayZero (d : M) : delayN s i (pairN (lit 0) d) = Z := by
  rw [delayN,readLeaf _ (ltLit (show 0 < 3 by decide))]
  simp (config := {decide := true}) only [sinker,at1,pra_eval,eqvE,eqvLit,ite_false] <;> rfl

theorem delayEq (t x y : M) :
    delayN s i (bin 1 t (pairN x y)) = chosenN s i x := by
  rw [bin,delayN,readLeaf _ (ltLit (show 1 < 3 by decide))]
  simp only [sinker,at1,pra_eval,eqvE,eqvHit _ _ rfl]

theorem delayMem (t x y : M) :
    delayN s i (bin 2 t (pairN x y)) = Z := by
  rw [bin,delayN,readLeaf _ (ltLit (show 2 < 3 by decide))]
  simp (config := {decide := true}) only [sinker,at1,pra_eval,eqvE,eqvLit,ite_false] <;> rfl

theorem delayNeg (a : M) : delayN s i (pairN (lit 3) a) = O := by
  rw [delayN,readNeg]
  simp only [sinker,closeD,at1,pra_eval,eqvE,eqvHit _ _ rfl] <;> rfl

theorem delayImp (a b : M) :
    delayN s i (bin 4 a b) = S (delayN s i b) := by
  rw [bin,delayN,readPair _ (ltLit (show 3 < 4 by decide)) (ltLit (show 4 < 7 by decide))]
  simp (config := {decide := true}) only [sinker,closeD,at1,pra_eval,eqvE,eqvLit,ite_false,ite_true] <;> rfl

theorem delayAnd (a b : M) :
    delayN s i (bin 5 a b) = O := by
  rw [bin,delayN,readPair _ (ltLit (show 3 < 5 by decide)) (ltLit (show 5 < 7 by decide))]
  simp (config := {decide := true}) only [sinker,closeD,at1,pra_eval,eqvE,eqvLit,ite_false,ite_true] <;> rfl

theorem delayOr (a b : M) :
    delayN s i (bin 6 a b) = lit 2 := by
  rw [bin,delayN,readPair _ (ltLit (show 3 < 6 by decide)) (ltLit (show 6 < 7 by decide))]
  simp (config := {decide := true}) only [sinker,closeD,at1,pra_eval,eqvE,eqvLit,ite_false,ite_true] <;> rfl

theorem delayAll (t a : M) : delayN s i (bin 7 t a) = Z := by
  rw [bin,delayN,readQuant _ (leR (lit 7))]
  simp (config := {decide := true}) only [sinker,closeD,at1,pra_eval,eqvE,eqvLit,ite_false,ite_true] <;> rfl

theorem delayEx' {b : M} (h : lit 8 ≤ₚ b) (t a : M) :
    delayN s i (pairN b (pairN t a)) = O := by
  rw [delayN,readQuant _ (leTrans (leStep _) h)]
  have k (n : Nat) (g : n < 8) : b ≠ lit n := (ltNe (leTrans (ltLit g) h)).symm
  simp only [sinker,at1,closeD,pra_eval,eqvE,eqvMiss _ _ (k 3 (by decide)),eqvMiss _ _ (k 4 (by decide)),
    eqvMiss _ _ (k 5 (by decide)),eqvMiss _ _ (k 6 (by decide)),eqvMiss _ _ (k 7 (by decide))] <;> rfl

theorem delayEx (t a : M) : delayN s i (bin 8 t a) = O := delayEx' s i (leR _) t a

#print axioms delayEq
#print axioms delayImp
end Aperture.PRA.Finite.Expr.Plain
