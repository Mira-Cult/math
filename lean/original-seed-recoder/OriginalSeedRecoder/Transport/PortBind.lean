import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.PortRows
import OriginalSeedRecoder.Transport.OmegaChangeM

/-! Context weakening keeps the absolute names fixed; only their lookup ages change. Both sides of the sequent use the same binder operation. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
def ctxB (s g : M) := cond s (consN (View.numeral (variableN Z)) (weak g)) (lift (weak g))

declare_model_quote qContextB for ctxB [s, g]

theorem ctxBWidth (s g : M) : width (ctxB s g) = newLN s (width g) := by
  rcases Checker.peel s with rfl|⟨i,rfl⟩
  · rw [ctxB,condZ,widthCons,weakLength,newLN,condZ]
  · rw [ctxB,condS,liftLength,weakLength,newLN,condS]

theorem portL (e a : M) : port Z e a = View.interp e a := by rw [port,condZ]
theorem portR (e a : M) : port O e a = View.neg (View.interp e a) := by
  rw [port,show (O : M) = S Z from rfl,condS]

theorem portW (f e a : M) : wk (port f e a) = port f (View.wkScope e) a := by
  rcases Checker.peel f with rfl|⟨j,rfl⟩
  · rw [portL,portL,View.wkInterp]
  · rw [port,condS,View.wkNeg,View.wkInterp,port,condS]

variable {f e g xs ns : M}

theorem Ports.step (v : Ports f e g xs ns) (t : M) :
    Ports f (View.wkScope e) (consN t (weak g)) xs ns := by
  refine ⟨v.1,?_⟩
  intro i h
  rw [←portW];exact (v.2 i h).next _

theorem Ports.bindAt (v : Ports f e g xs ns) (a : M) :
    Ports f (View.wkScope e) (consN (wk (port f e a)) (weak g))
      (consN a xs) (consN (width g) ns) := by
  refine .cons ?_ (v.step _)
  rw [←portW,←weakLength g]
  exact Var.here _ _

theorem Ports.bindL (v : Ports Z e g xs ns) (a : M) :
    Ports Z (View.wkScope e) (consN (wk (View.interp e a)) (weak g))
      (consN a xs) (consN (width g) ns) := by
  rw [←portL];exact v.bindAt a

theorem Ports.bindR (v : Ports O e g xs ns) (a : M) :
    Ports O (View.wkScope e) (consN (wk (View.neg (View.interp e a))) (weak g))
      (consN a xs) (consN (width g) ns) := by
  rw [←portR];exact v.bindAt a

#print axioms Ports.bindAt
end Aperture.PRA.Finite.Expr.Plain
