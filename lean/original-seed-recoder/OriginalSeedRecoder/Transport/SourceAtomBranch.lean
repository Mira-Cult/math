import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceDisplace
import OriginalSeedRecoder.Transport.SourceConnectJoin
import OriginalSeedRecoder.Transport.PortCongr

/-! Both branches are rerouted under three ordinary binders.  A
    conjunction shares a single context but uses different slots; a
    disjunction has distinct contexts and uses the same slot number. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss ltLit)
open BoolCode (both either)
namespace Relay
open Checker (bin normT normN normF dataN pairEq FormData formShape termSub)
variable {M : Type} [Ops M] [Model M]
variable {s i j k e d a b x y t c n f r l u w h v D g : M}

open View (arr neg double conj disj quant equal interp tm lookup wkScope Normal depth vArr vNeg
  hArr hNeg hDouble hConj hDisj hWk wkArr wkNeg wkDouble nArr nNeg)
open PA (plus plusNeat prev previous last newest abstractNeg wkBot normalBot)
open Stable (third thirdT)
variable {z p q L R X Y : M}

def andBand (b z x y : M) :=
  grow (grow (grow z (joined b z x y)) (wk (origin b z x))) (wk (wk (origin b z y)))
def orBand (b z x y a : M) := grow (orZone b z x y) (wk (wk (origin b z a)))
def askChild (b z x i : M) := fetchAt (ports (sink b z x)) i

def andBuild (x y X Y w l r : M) :=
  lamAt (arr X (neg Y)) (appAt w (lamAt (wk x) (lamAt (wk (wk y))
    (appAt (appAt (third (wk (wk (wk (arr X (neg Y)))))) l) r))))
def orBuild (x y X Y w l r : M) :=
  lamAt (neg X) (lamAt (wk (neg Y))
    (appAt (appAt w (lamAt (wk (wk x)) (appAt (third (wk (wk (wk (neg X))))) l)))
      (lamAt (wk (wk y)) (appAt (prev (wk (wk (wk (neg Y))))) r))))
def andCert (b z x y w l r : M) :=
  andBuild (origin b z x) (origin b z y) (target b z x) (target b z y) w l r
def orCert (b z x y w l r : M) :=
  orBuild (origin b z x) (origin b z y) (target b z x) (target b z y) w l r
declare_model_quote qandBand for andBand [a, b, c, d] at z
declare_model_quote qorBand for orBand [a, b, c, d, e] at z
declare_model_quote qaskChild for askChild [a, b, c, d] at z
declare_model_quote qandBuild for andBuild [a, b, c, d, e, f, g] at z
declare_model_quote qorBuild for orBuild [a, b, c, d, e, f, g] at z
declare_model_quote qandCert for andCert [a, b, c, d, e, f, g] at z
declare_model_quote qorCert for orCert [a, b, c, d, e, f, g] at z

theorem andSize (b z x y : M) : width (ports (andBand b z x y)) = S (S (S (width (ports z)))) := by
  rw [andBand,widthGrow,widthGrow,widthGrow]
theorem orSize (b z x y a : M) : width (ports (orBand b z x y a)) = S (S (S (width (ports z)))) := by
  rw [orBand,orZone,widthGrow,widthGrow,widthGrow]
theorem askProgram (en : Normal (scope z)) (b x i : M) :
    program (askChild b z x i) = useN (width (ports z) ⊕ₚ offset b x) i := by
  rw [askChild,fetchAt,variableAt,program,box,sndPair,fstPair,sinkWidth _ _ _ en];rfl

end Relay
end Aperture.PRA.Finite.Expr.Plain
