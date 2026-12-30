import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceSides

/-! First-order delayed contexts. A zone packages a scope, ghost
    environment and value ports. All shifts here are ordinary binds:
    they do not allocate a new name. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

namespace Relay
open View (arr neg double conj disj quant equal interp tm lookup wkScope Normal depth)
open Checker (bin substM underM)
open Exec (ltLit less large small)



def zone (e D g : M) := pairN e (pairN D g)
def scope (z : M) := F z
def ghost (z : M) := F (G z)
def ports (z : M) := G (G z)
def grow (z a : M) := zone (wkScope (scope z)) (consN O (ghost z)) (PA.plus (ports z) a)
def order (s i j k : M) := pairN s (pairN i (pairN j k))
def A (b : M) := F b
def I (b : M) := F (G b)
def J (b : M) := F (G (G b))
def K (b : M) := G (G (G b))

declare_model_quote qSourcezone for zone [e, D, g]
declare_model_quote qSourcescope for scope [z]
declare_model_quote qSourceghost for ghost [z]
declare_model_quote qSourceports for ports [z]
declare_model_quote qSourcegrow for grow [z, a]
declare_model_quote qSourceorder for order [s, i, j, k]
declare_model_quote qSourceA for A [b]
declare_model_quote qSourceI for I [b]
declare_model_quote qSourceJ for J [b]
declare_model_quote qSourceK for K [b]

theorem zoneEq (z : M) : zone (scope z) (ghost z) (ports z) = z := by
  rw [zone,scope,ghost,ports,pair_decode,pair_decode]
theorem orderEq (b : M) : order (A b) (I b) (J b) (K b) = b := by
  rw [order,A,I,J,K,pair_decode,pair_decode,pair_decode]
theorem scopeGrow (z a : M) : scope (grow z a) = wkScope (scope z) := fstPair ..
theorem ghostGrow (z a : M) : ghost (grow z a) = consN O (ghost z) := by
  rw [grow,ghost,zone,sndPair,fstPair]
theorem portsGrow (z a : M) : ports (grow z a) = PA.plus (ports z) a := by
  rw [grow,ports,zone,sndPair,sndPair]
theorem widthGrow (z a : M) : width (ports (grow z a)) = S (width (ports z)) := by
  rw [portsGrow,widthPlus]

def target (b z a : M) := side (scope z) (A b) (I b) (K b) a
def origin (b z a : M) := side (scope z) (A b) (I b) (J b) a
def reverse (b : M) := order (A b) (I b) (K b) (J b)
declare_model_quote qSourcetarget for target [b, z, a]
declare_model_quote qSourceorigin for origin [b, z, a]
declare_model_quote qSourcereverse for reverse [b]

theorem originGrow (b z a y : M) : origin b (grow z y) a = wk (origin b z a) := by
  rw [origin,scopeGrow,←sideWk];rfl
theorem targetGrow (b z a y : M) : target b (grow z y) a = wk (target b z a) := by
  rw [target,scopeGrow,←sideWk];rfl
theorem targetGood {z : M} (h : Normal (scope z)) (b a : M) : Good (target b z a) :=
  sideGood h ..
theorem originGood {z : M} (h : Normal (scope z)) (b a : M) : Good (origin b z a) :=
  sideGood h ..
end Relay
end Aperture.PRA.Finite.Expr.Plain
