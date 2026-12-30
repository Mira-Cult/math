import OriginalSeedRecoder.Transport.PortTransOps

/-! Leaf equations for transport over all model-coded terms. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk
open JourneyLaw
open Exec (ltLit)
open Checker (bin)

omit [Model M] in
theorem directC (v s a i n f r l u : M) :
    runJ transport a (frameN v s i n f r l u) = congrN v s a i n f r l u := by
  rfl

variable (v s i n f r l u : M)

theorem congrZero (d : M) : congrN v s (pairN (lit 0) d) i n f r l u = u := by
  rw [←directC,leafJ _ (ltLit (show 0 < 3 by decide)),atomArm _ (low (by decide))]
  simp only [Walk.transport,atomC,at1,fu,frameN,pra_eval]

theorem congrEq (t x y : M) :
    congrN v s (bin 1 t (pairN x y)) i n f r l u =
      let w := cond (chosenN (S s) i x) u (transN s (useN l r) u)
      cond (chosenN (S s) i y) w (transN s w (useN (S l) f)) := by
  rw [bin,←directC,leafJ _ (ltLit (show 1 < 3 by decide)),atomArm _ (low (by decide))]
  simp only [Walk.transport,atomC,at1,fs,fu,fl,fi,fr,fe,frameN,pra_eval]

theorem congrMem (t x y : M) :
    congrN v s (bin 2 t (pairN x y)) i n f r l u =
      let q := applyN v n (S l) x (useN (S l) f) (atWN v t)
      let b := feedN (bindN (bindN (bindN (feedN (replayN (varN O))
        (transN s (useN (S (S l)) f) (varN O)))))) u
      cond (chosenN (S s) i y) (cond (chosenN (S s) i x) u b) (feedN (dirN t O q) u) := by
  rw [bin,←directC,leafJ _ (ltLit (show 2 < 3 by decide)),atomArm _ (low (by decide))]
  simp only [Walk.transport,atomC,at1,fs,fu,fl,fi,fg,fn,fe,plus2,frameN,pra_eval] <;> rfl

#print axioms congrMem
end Aperture.PRA.Finite.Expr.Plain
