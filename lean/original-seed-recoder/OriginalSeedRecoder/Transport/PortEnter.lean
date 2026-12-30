import OriginalSeedRecoder.Transport.PortEnv
import OriginalSeedRecoder.Transport.PortFocus
import OriginalSeedRecoder.Transport.SourceGood
import OriginalSeedRecoder.Transport.OmegaLiftSet

/-! Reattach either side of the sequent after an eigenvariable introduction. Positive sorts move slot ages as well as weakening their contents. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
theorem portLiftS {c a : M} (s f e : M) (h : Checker.wfM c a ≠ Z) :
    port f (View.enter e (S s)) (Checker.liftM (S s) Z a) =
      ageShift Z (wk (port f e a)) := by
  rcases Checker.peel f with rfl|⟨j,rfl⟩
  · rw [portL,portL];exact View.liftS s e h
  · have v : mobile Z (wk (View.interp e a)) := mobileShift (interpMobile e a) Z O
    rw [port,condS,port,condS,View.wkNeg,View.ageNeg v,View.liftS s e h]

variable {c e g f xs ns : M}

theorem Ports.enterSet (v : Ports f e g xs ns) (s : M) (w : Checker.clear c xs ≠ Z) :
    Ports f (View.enter e (S s)) (ctxB (S s) g) (Checker.move (S s) xs) ns := by
  refine v.enterCore _ w ?_
  intro a j h hv;rw [portLiftS _ _ _ h,ctxB,condS];exact hv.poly

theorem Ports.enter (v : Ports f e g xs ns) (s : M) (w : Checker.clear c xs ≠ Z) :
    Ports f (View.enter e s) (ctxB s g) (Checker.move s xs) ns := by
  rcases Checker.peel s with rfl|⟨j,rfl⟩
  · exact v.enterNat w
  · exact v.enterSet _ w

#print axioms Ports.enter
end Aperture.PRA.Finite.Expr.Plain
