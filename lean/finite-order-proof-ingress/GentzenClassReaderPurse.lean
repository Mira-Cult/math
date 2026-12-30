import GentzenStaticPurse
import StockLazyUnifiedRigidReader

namespace Aperture.Tier.RigidLazyCompiler.Reader
open Aperture.Pure (S Locals Config)
open Aperture.Pure.Oracle.EagerPairIngress (QuietStep Span QuietValue)
open Aperture.Gentzen.TypedRedexEnvelope.WriterTyping
open Aperture.Pure.Online (zero)

def Mono.costType : Mono → Aperture.Gentzen.TypedRedexEnvelope.Ty
  | .atom => .atom
  | .arr a b => .arr a.costType b.costType

theorem costIndex {G : List Mono} {i : Nat} {a : Mono} (h : G[i]? = some a) :
    (G.map Mono.costType)[i]? = some a.costType := by
  simp only [List.getElem?_map,h,Option.map_some]

def Typed.toSimple {G : List Mono} {m : S} {a : Mono} (t : Typed G m a) :
    SimpleS (G.map Mono.costType) m a.costType :=
  match t with
  | .var h => .var (costIndex h)
  | .lam b => .lam b.toSimple
  | .app f x => .app f.toSimple x.toSimple

def finiteQuote {m : S} {a : Mono} (t : Typed [] m a) : Nat :=
  exactStaticQuote t.toSimple

theorem emittedQuietSelected {m : S} {a : Mono} (t : Typed [] m a) (ρ : Locals) :
    ∃ x n, QuietValue m ρ x n ∧ n ≤ finiteQuote t := by
  obtain ⟨x,n,r⟩ := closedSelected t.toSimple ρ
  exact ⟨x,n,r,runWithinStaticQuote t.toSimple r⟩

theorem emittedPrefixBound {m : S} {a : Mono} (t : Typed [] m a) {ρ : Locals}
    {q : Config} {n : Nat} (pre : Span (.eval m ρ .done) n q) :
    n ≤ finiteQuote t :=
  everyPrefixWithin t.toSimple pre

theorem emittedActualSpends {m : S} {a : Mono} (t : Typed [] m a) {ρ : Locals}
    {q q' : Config} {n : Nat} (pre : Span (.eval m ρ .done) n q)
    (e : QuietStep q q') :
    finiteQuote t - (n+1) < finiteQuote t - n :=
  everyNextSpends t.toSimple pre e

#print axioms Typed.toSimple
#print axioms emittedQuietSelected
#print axioms emittedPrefixBound
#print axioms emittedActualSpends
end Aperture.Tier.RigidLazyCompiler.Reader
