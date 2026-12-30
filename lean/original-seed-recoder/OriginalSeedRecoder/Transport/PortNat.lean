import OriginalSeedRecoder.Transport.PortNumeric
import OriginalSeedRecoder.Transport.SourceStable

/-! Numerical equality elimination using the actual stability certificate. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
open View (equal tm interp depth)
open Checker (hasM substM)

def transportNatCert (v e g ns x y a i j : M) := transportNatWith stabCert v e g ns x y a i j

@[omega_quote] theorem qTransportNatCert (v e g ns x y a i j : PR 1) (u : M) :
    at1 (transportNatCert v e g ns x y a i j) u =
      transportNatCert (at1 v u) (at1 e u) (at1 g u) (at1 ns u) (at1 x u) (at1 y u)
        (at1 a u) (at1 i u) (at1 j u) := by
  simp only [transportNatCert,transportNatWith,omega_quote]

theorem transportNatT {c e D g ns x y a i j d v : M}
    (ok : Clean g) (en : View.Normal e) (k : depth a ⊕ₚ lit 16 ≤ₚ d)
    (n : Nums c e D g ns) (hx : hasM c Z x ≠ Z) (hy : hasM c Z y ≠ Z)
    (h : Var g i (equal Z (tm e x) (tm e y)))
    (t : Var g j (interp e (substM Z Z x a))) :
    Proves nativeB v d D g (transportNatCert v e g ns x y a i j)
      (substN v Z a ns (width g) i j) (interp e (substM Z Z y a)) :=
  transportNatBy stabCert (fun _ u s => stableT ok u s) ok en k n hx hy h t

#print axioms transportNatT
end Aperture.PRA.Finite.Expr.Plain
