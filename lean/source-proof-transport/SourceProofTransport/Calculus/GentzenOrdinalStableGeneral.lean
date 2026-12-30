import SourceProofTransport.Calculus.GentzenOrdinalBurstPR

namespace Aperture.Tier.GentzenTypedECompositional.OnlineQuote.StableBurst
open Aperture.Pure.Oracle (E Data)
open Aperture.Pure (extend)
open Aperture.Descent (Stream)
open Aperture.Tier.Native.Ask (Check)

local notation "ℕₜ" => Ty.ground

/-- Exact hereditary closure law for the actual stable producer. The
future receiver may have any admitted countable plan whatsoever:
the source adds a finite prefix to its plan, with no depth premise
and no local evaluation of its future replies. -/
theorem stableValue_prefix (ρ : Env) (R : Data → Type) (k : Data)
    (receiver : Invω Witness R k) :
    (stableValue ρ R k receiver).plan = ticks 14 (receiver (.num 0) ⟨rfl⟩).plan := rfl

def withObserver (Δ : Source.Frame c) (ρ : Env) (i : Nat) (R : Data → Type)
    (receiver : Invω Witness R (ρ i)) :
    Online (.run (.bind (realizeE Δ) (.call 0 (i+1))) ρ) R :=
  (actualStable Δ ρ R).bindE (fun f actual => (actual (ρ i) receiver).parent
    (Actual.call (ρ:=extend f ρ) (i:=0) (j:=i+1)))

def withObserverTyped (Δ : Source.Frame c) (i : Nat) (atSeat : Δ.types[i]? = some O) :
    Check 0 Δ.types (.bind (realizeE Δ) (.call 0 (i+1))) ℕₜ :=
  .bind (Source.realizeTyped (Source.stable Source.numeric c goal (by decide +kernel))
    src Δ .nil .nil).typing (.call (a:=O) rfl atSeat)

theorem withObserver_prefix (Δ : Source.Frame c) (ρ : Env) (i : Nat) (R : Data → Type)
    (receiver : Invω Witness R (ρ i)) :
    (withObserver Δ ρ i R receiver).plan = ticks 23 (receiver (.num 0) ⟨rfl⟩).plan := rfl

def RankExpr.later : Nat → RankExpr → RankExpr
  | 0, a => a
  | n+1, a => .successor (later n a)

theorem prefix_rank {α : Type} (n : Nat) (p : Plan α) :
    (ticks n p).rankExpr = RankExpr.later n p.rankExpr := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ticks,Plan.rankExpr,RankExpr.later,ih]

theorem withObserver_rank (Δ : Source.Frame c) (ρ : Env) (i : Nat) (R : Data → Type)
    (receiver : Invω Witness R (ρ i)) :
    (withObserver Δ ρ i R receiver).plan.rankExpr =
      RankExpr.later 23 (receiver (.num 0) ⟨rfl⟩).plan.rankExpr := by
  rw [withObserver_prefix,prefix_rank]

/-- Even fixed result and one read do not restrict an arbitrary
function-valued Plan to PR. Its child timing can encode any sequence. -/
def encodeSequence (f : Nat → Nat) : Plan Unit :=
  .ask 0 (fun n => ticks (f n) (.done ()))

theorem encodeSequence_trace (f : Nat → Nat) (g : Stream) :
    (encodeSequence f).trace g = .read 0 (g 0) :: List.replicate (f (g 0)) .tick := by
  change .read 0 (g 0) :: (ticks (f (g 0)) (.done ())).trace g = _
  rw [ticks_only]

#print axioms withObserverTyped
#print axioms withObserver_rank
#print axioms encodeSequence_trace
end Aperture.Tier.GentzenTypedECompositional.OnlineQuote.StableBurst
