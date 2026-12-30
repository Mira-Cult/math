import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.PortCompre

/-! Primitive-recursive assembly of the comprehension certificate, parametrized by the set-transport certificate. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
open View (wkScope part edge pt older over point equal fresh quant arr double neg inside scopeBox
  specialized component interp enter depth eH hInterp hDouble hArr hEqual hEquiv hWk
  normalPush normalScope normalEnter nEqual witness alias)
open Checker (ContextOK pushM wfM normF)
variable {c e s g D n d x y a v i j u p : M}
namespace Package

def Quotes (T : Move (PR 1)) (U : Move M) : Prop :=
  ∀ (v g e n s i j a p q : PR 1) (z : M),
    at1 (T v g e n s i j a p q) z =
    U (at1 v z) (at1 g z) (at1 e z) (at1 n z) (at1 s z) (at1 i z) (at1 j z)
      (at1 a z) (at1 p z) (at1 q z)

declare_model_quote qTestTy for testTy [e, s, a] at z
declare_model_quote qTwiceTerm for twiceTerm [s, a] at z unfolding [twiceTerm, Checker.liftM, readN, result]
declare_model_quote qTwiceScope for twiceScope [s, e, x, y] at z

theorem quoted {T : Move (PR 1)} {U : Move M} (h : Quotes T U) (v g e n s a : PR 1) (z : M) :
    at1 (compCert T v g e n s a) z =
      compCert U (at1 v z) (at1 g z) (at1 e z) (at1 n z) (at1 s z) (at1 a z) := by
  unfold Quotes at h
  simp only [compCert,specCert,setCert,makeBoxCert,closeBoxCert,closeSlotCert,insertCert,h,omega_quote]

#print axioms quoted
end Package
end Aperture.PRA.Finite.Expr.Plain
