import StockSponsorSourceAddressFromLocator
import StockSponsorSourceLocate
import StockSponsorProviderFromAddress

/-! Exact rooted entrance for the existing six-family theory provider.
Only the original Root word and its selected source path are numeric
inputs. The output is the original authored Plan, not an activation or
an authorization inferred from equality of material. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsorProviderRooted
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)
open StockIndexedCutTree (Frame)
open StockSponsor.Static
open StockSponsorSourceLocate (locatePR locate_exact)
open StockSponsorSourceAddressFromLocator (extract address)
open Aperture.Bridge (PR test)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (root)
open StockIndexedUnifiedPRScaffold (vec)

def addressPR : PR 2 := extract locatePR
def fromRoot : PR 2 := StockSponsorProviderFromAddress.compose addressPR

theorem exactAddress {R : Root} {k : Nat} {F : Frame} (hk : 1 < k) (h : Handle R k F) :
    test addressPR (root R) (vec h.source.path) =
      code (Occurrence.address (Occurrence.locate hk h))+1 :=
  StockSponsorSourceAddressFromLocator.exact locatePR (locate_exact h.source.original)

theorem actual {R : Root} {k : Nat} {F : Frame} (hk : 1 < k) (h : Handle R k F)
    (kind : (StockTheoryLeafEnvelope.asRule h.source.cursor.proof).isSome = true) :
    test fromRoot (root R) (vec h.source.path) =
      Occurrence.written (Occurrence.locate hk h)+1 :=
  StockSponsorProviderFromAddress.actual addressPR hk h kind (exactAddress hk h)

#print axioms exactAddress
#print axioms actual
end StockSponsorProviderRooted
