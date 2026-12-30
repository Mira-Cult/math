import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.PortMove
import OriginalSeedRecoder.Transport.SourcePABase
import OriginalSeedRecoder.Transport.ZeroNumPorts
import OriginalSeedRecoder.Transport.OmegaNumForm

/-! Entering a binder. A number contributes one fresh absolute name; a positive sort contributes only a ghost entry and shifts exposed ages. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
def ghostB (s D : M) := consN (cond s O Z) D

declare_model_quote qGhostB for ghostB [s, D]

variable {c e D g n f xs ns i : M}

theorem Var.enterToken (v : Var g i token) (s : M) :
    Var (ctxB s g) i token := by
  rcases Checker.peel s with rfl|⟨j,rfl⟩
  · rw [ctxB,condZ]
    have r := v.next (View.numeral (variableN Z))
    rw [PA.wkToken] at r;exact r
  · rw [ctxB,condS]
    have r := v.poly
    rw [PA.wkToken,token,ageRigid] at r;exact r

theorem Clean.enterB (w : Clean g) (s : M) : Clean (ctxB s g) := by
  rcases Checker.peel s with rfl|⟨j,rfl⟩
  · rw [ctxB,condZ]
    exact w.next (goodNumber (PA.normalVar _))
  · rw [ctxB,condS];exact w.weaker.raised

theorem Nums.enterB (w : Nums c e D g n) (h : Checker.ContextOK c) (s : M) (p : s <ₚ F c) :
    Nums (Checker.pushM c s) (View.enter e s) (ghostB s D) (ctxB s g)
      (newNN s (width g) n) := by
  rcases Checker.peel s with rfl|⟨j,rfl⟩
  · rw [ghostB,ctxB,newNN,condZ,condZ,condZ];exact w.addNumber h p
  · rw [ghostB,ctxB,newNN,condS,condS,condS];exact w.addName h j

theorem portLiftN (f e a : M) :
    port f (View.enter e Z) (Checker.liftM Z Z a) = wk (port f e a) := by
  rw [portW,port,View.enter,View.liftN,port]

theorem Ports.enterNat (v : Ports f e g xs ns) (w : Checker.clear c xs ≠ Z) :
    Ports f (View.enter e Z) (ctxB Z g) (Checker.move Z xs) ns := by
  refine v.enterCore _ w ?_
  intro a j _ hv;rw [portLiftN,ctxB,condZ];exact hv.next _

#print axioms Nums.enterB
#print axioms Clean.enterB
#print axioms Var.enterToken
#print axioms Ports.enterNat
end Aperture.PRA.Finite.Expr.Plain
