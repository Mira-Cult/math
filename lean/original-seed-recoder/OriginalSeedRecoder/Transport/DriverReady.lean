import PrimitiveDescent.Internal.DriverReady
import OriginalSeedRecoder.Transport.NativeComplete
import OriginalSeedRecoder.Transport.NativePath
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace StockDriverReady
open Z3Source Aperture.Bridge Aperture.Graded Aperture.Graded.PrimitiveDescent DescentReview
open Aperture.Code (unary)
open Aperture.PRA.Finite.Expr.Native

theorem at1Nat (f : PR 1) (x : Nat) : Aperture.PRA.at1 f x = unary f x := rfl
theorem at2Nat (f : PR 2) (x y : Nat) : Aperture.PRA.at2 f x y = test f x y := rfl

theorem actualWideAccepted (x n : Nat) (h : unary Q.uniform x = 1) :
    unary Wide.literalValid (test wideChain n x) = 1 := by
  have check : Aperture.PRA.at1 Q.uniform x = Aperture.PRA.O := by
    rw [at1Nat]
    exact h
  have path := packedPath (M:=Nat) checkedLegal x n 0 check
  have valid : Aperture.PRA.at1 Wide.literalValid (Aperture.PRA.at2 wideChain n x) = Aperture.PRA.O :=
    path.1
  rw [at2Nat,at1Nat] at valid
  exact valid

theorem emptyReady (g : Nat) (p : Pf)
    (ok : infer (Ctx.empty (g+2)) p = some ⟨[],[]⟩) :
    ∀ n, Ready (Source.body g p (Syntax.reserve g p)) start n := by
  let b := Source.body g p (Syntax.reserve g p)
  have check : unary Q.uniform (Walk.input g p) = 1 :=
    (Q.uniform_ok _).mpr ((Read.raw_ok _ _).mpr ⟨g,p,rfl,ok⟩)
  apply readyAll b
  intro n
  have valid := actualWideAccepted (Walk.input g p) n check
  rw [wideChain,Encoded.composeSpec,Walk.buildSpec ok] at valid
  exact valid

theorem contradictionReady (g : Nat) (p : Pf)
    (ok : infer (Ctx.empty (g+2)) p = some DescentReview.Native.falseSeq) :
    ∀ n, Ready (Source.body g (close01 p) (Syntax.reserve g (close01 p))) start n :=
  emptyReady g (close01 p) (close01_ok ok)

#print axioms actualWideAccepted
#print axioms emptyReady
#print axioms contradictionReady
end StockDriverReady
