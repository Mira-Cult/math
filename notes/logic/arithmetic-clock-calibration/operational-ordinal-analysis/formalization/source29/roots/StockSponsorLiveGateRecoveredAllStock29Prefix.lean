import StockSponsorLiveAtlasAllStock29NumericCoverage
import StockSponsorLiveGateScopedGeneratedPrefix
import StockIndexedSponsorGateBare

/-! Complete scoped atlas and real Body at one actual original Root.
Only the original Root word, runtime prefix index, and fixed PR response
stream are numerical inputs. The proof discharges, rather than assumes,
all local source descriptor cases and the exact compiled Body. -/
set_option warningAsError true
set_option autoImplicit false

namespace StockSponsor.Live.Gate.Numeric
open Aperture.Bridge (PR test)
open Aperture.Tier.RigidLazyCompiler
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (rootHandle)
open Z3Source (Seq infer)
open StockSponsor.Live.Gate.CursorPR (arenaJob)
open StockSponsor.Live.Gate.DirectLocal (stateOption)
open StockSponsor.Live.OrdinaryHeadResolve (rootWords rootDatum)
open StockSponsor.Live.AtlasLocal.AllStock29Numeric (allStockPacketPR allStockPacketExact)
open StockIndexedSponsorGateFromRoot (rootBody actualBody)
open StockIndexedSponsorSparseRecoverProof (actualRecovery)

def recoveredAllStock29Prefix (stream : PR 1) : PR 2 :=
  prefixWithBooks (Atlas.bareAtlas allStockPacketPR) (rootBody actualRecovery) stream

theorem recoveredAllStock29PrefixExact (stream : PR 1)
    (r : Root) (q : Seq) (ok : infer r.context r.original = some q) (hk : 1 < r.context.length)
    (n : Nat) :
    let arena := rootDatum hk (SourceCodes.root r) (rootHandle r q ok hk)
    test (recoveredAllStock29Prefix stream) n (SourceCodes.root r) =
      stateOption (arenaJob (rootWords (SourceCodes.root r))) arena
        (Machine.compute hk (rootHandle r q ok hk) (Aperture.Code.unary stream) n) := by
  apply scopedGeneratedPrefix allStockPacketPR (rootBody actualRecovery) stream r q ok hk _
    (actualBody actualRecovery r hk q ok) n
  intro u _
  have exactPacket := allStockPacketExact hk u
  rcases u with ⟨F,u⟩
  exact exactPacket

#print axioms recoveredAllStock29PrefixExact
end StockSponsor.Live.Gate.Numeric
