import StockSponsorLiveGateCanonicalPfPrefixInput
import StockSponsorLiveGateRecoveredAllStock29Prefix

/-! Recovered actual Body, source books and same machine prefix from
the original canonical bare Pf and prefix index alone. The exact
all29 original atlas discharges the whole source domain. -/
set_option warningAsError true
set_option autoImplicit false

namespace StockSponsor.Live.Gate.Numeric
open Aperture.Bridge (PR test)
open Aperture.Tier.RigidLazyCompiler
open StockSponsor (uniformCheck)
open StockIndexedUnifiedBadTotal (source01)
open StockLazyShellLocal (rootHandle)
open Z3Source (Pf Seq)
open StockSponsor.Live.Gate.CursorPR (arenaJob)
open StockSponsor.Live.Gate.DirectLocal (stateOption)
open StockSponsor.Live.OrdinaryHeadResolve (rootWords rootDatum)

def barePfAllStock29Prefix (stream : PR 1) : PR 2 :=
  prefixOnCanonicalPf (recoveredAllStock29Prefix stream)

theorem barePfAllStock29PrefixExact (stream : PR 1) (p : Pf) (q : Seq)
    (ok : uniformCheck p = some q)
    (n : Nat) :
    let r := source01 (Z3Source.Support.level p) p
    let hk := StockSponsor.Static.width p
    let h := rootHandle r q ok hk
    let arena := rootDatum hk (SourceCodes.root r) h
    test (barePfAllStock29Prefix stream) n (SourceCodes.proof p) =
      stateOption (arenaJob (rootWords (SourceCodes.root r))) arena
        (Machine.compute hk h (Aperture.Code.unary stream) n) := by
  unfold barePfAllStock29Prefix
  rw [prefixOnCanonicalPfAdmitted _ p n q ok]
  exact recoveredAllStock29PrefixExact stream (source01 (Z3Source.Support.level p) p) q ok (StockSponsor.Static.width p) n

theorem barePfAllStock29Refuses (stream : PR 1) (p : Pf) (n : Nat) (bad : uniformCheck p = none) :
    test (barePfAllStock29Prefix stream) n (SourceCodes.proof p) = 0 :=
  prefixOnCanonicalPfRefuses (recoveredAllStock29Prefix stream) p n bad

#print axioms barePfAllStock29PrefixExact
#print axioms barePfAllStock29Refuses
end StockSponsor.Live.Gate.Numeric
