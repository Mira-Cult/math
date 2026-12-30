import OriginalSeedRecoder.Transport.SourceAtomPoint

namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss ltLit)
open BoolCode (both either)
namespace Relay
open Checker (bin normT normN normF dataN pairEq FormData formShape termSub)
variable {M : Type} [Ops M] [Model M]
variable {s i j k e d a b x y t c n f r l u w h v D g : M}

/-! Bottom ignores payload even when that payload is not canonical. -/
theorem sideZero (e s i j a : M) : side e s i j (pairN (lit 0) a) = bot := by
  have h : Checker.substM (S s) i (pairN (S s) j) (pairN (lit 0) a) = pairN (lit 0) a := by
    rw [Checker.substM,readLeaf _ (t:=lit 0) (Exec.ltLit (show 0 < 3 by decide))]
    simp only [DescentReview.Q.substF,DescentReview.Q.change,at1,pra_eval,lit,condZ]
  rw [side,h,View.interpLeaf (ltLit (show 0 < 3 by decide)),View.leaf,lit,condZ]

theorem zeroT (src : Proves nativeB v d D g w u (side e s i j (pairN (lit 0) a))) :
    Proves nativeB v d D g w (congrN v s (pairN (lit 0) a) i n f r (width g) u)
      (side e s i k (pairN (lit 0) a)) := by
  rw [congrZero,sideZero];rw [sideZero] at src;exact src

#print axioms zeroT
end Relay
end Aperture.PRA.Finite.Expr.Plain
