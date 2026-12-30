import GentzenClassReaderPurse
import StockLazyUnifiedRigidBadSeed
import StockLazyUnifiedRigidRoot

namespace Aperture.Tier.RigidLazyCompiler.BadQuote
open Aperture.Pure (S Locals Config)
open Aperture.Pure.Oracle (compile)
open Aperture.Pure.Online (zero)
open Aperture.Pure.Oracle.EagerPairIngress (QuietStep Span QuietValue)
open StockArithmeticTerminal (badRoof)
open StockIndexedCutTree
open StockLazyShellLocal (Handle)
open StockTheoryLeafEnvelope (Root)

def launch {F : Frame} (b : Body F) : S :=
  .app (.app (compile (closeSeed F b.1)) zero) (.lam (.lam (.var 1)))

def quote {F : Frame} (ok : badRoof (bracket F) = true) (b : Body F) (quiet : QuietCode b.1) : Nat :=
  Reader.finiteQuote (pureBadS ok b quiet)

theorem quoteNoProofChoice {F : Frame} (ok₁ ok₂ : badRoof (bracket F) = true)
    (b : Body F) (q₁ q₂ : QuietCode b.1) : quote ok₁ b q₁ = quote ok₂ b q₂ := rfl

theorem selectedAtLaunch {F : Frame} (ok : badRoof (bracket F) = true)
    (b : Body F) (quiet : QuietCode b.1) (ρ : Locals) :
    ∃ v n, QuietValue (launch b) ρ v n ∧ n ≤ quote ok b quiet :=
  Reader.emittedQuietSelected (pureBadS ok b quiet) ρ

theorem launchPrefix {F : Frame} (ok : badRoof (bracket F) = true)
    (b : Body F) (quiet : QuietCode b.1) {ρ : Locals} {c : Config} {j : Nat}
    (pre : Span (.eval (launch b) ρ .done) j c) : j ≤ quote ok b quiet :=
  Reader.emittedPrefixBound (pureBadS ok b quiet) pre

theorem launchSpends {F : Frame} (ok : badRoof (bracket F) = true)
    (b : Body F) (quiet : QuietCode b.1) {ρ : Locals} {c c' : Config} {j : Nat}
    (pre : Span (.eval (launch b) ρ .done) j c) (step : QuietStep c c') :
    quote ok b quiet - (j+1) < quote ok b quiet - j :=
  Reader.emittedActualSpends (pureBadS ok b quiet) pre step

def sourceQuote? {R : Root} {k : Nat} {F : Frame} (hk : 1 < k) (u : Handle R k F)
    (roof : badRoof (bracket F) = true) : Option (S × Nat) :=
  (compile? hk (4*nodes u.source.cursor.proof) (.authored u)).map
    (fun out => (launch out.1,quote roof out.1 (quietEmission out.2)))

theorem exactAuthoredQuote {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    (u : Handle R k F) (rigid : IsRigid u.source.cursor.proof)
    (roof : badRoof (bracket F) = true) :
    ∃ b : Body F, ∃ issued : Emits hk (.authored u) b,
      sourceQuote? hk u roof = some (launch b,quote roof b (quietEmission issued)) := by
  obtain ⟨b,issued,pick⟩ := actualRigidCompilation hk u rigid
  exact ⟨b,issued,by rw [sourceQuote?,pick]; rfl⟩

theorem compiledActualSpend {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    (u : Handle R k F) (roof : badRoof (bracket F) = true) {m : S} {credit : Nat}
    (out : sourceQuote? hk u roof = some (m,credit))
    {ρ : Locals} {c c' : Config} {j : Nat} (pre : Span (.eval m ρ .done) j c)
    (step : QuietStep c c') : credit-(j+1) < credit-j := by
  unfold sourceQuote? at out
  cases chosen : compile? hk (4*nodes u.source.cursor.proof) (.authored u) with
  | none => simp [chosen] at out
  | some actual =>
    rw [chosen] at out
    have eq : (launch actual.1, quote roof actual.1 (quietEmission actual.2)) = (m,credit) :=
      Option.some.inj out
    have em : launch actual.1=m := congrArg Prod.fst eq
    have ec : quote roof actual.1 (quietEmission actual.2)=credit := congrArg Prod.snd eq
    rw [← em] at pre
    rw [← ec]
    exact launchSpends roof actual.1 (quietEmission actual.2) pre step

#print axioms quoteNoProofChoice
#print axioms launchPrefix
#print axioms exactAuthoredQuote
#print axioms compiledActualSpend
end Aperture.Tier.RigidLazyCompiler.BadQuote
