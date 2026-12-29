import FiniteOrderAnalysis.Internal.ApertureRecords
import GradedClocks.Internal.ApertureGradedReplay
import FiniteOrderAnalysis.Internal.ApertureTierProofOmega

/-! From the exact raw numerical tree to an actual strict order embedding
into valid physical history codes of the prescribed graded cap. The input
is still a checked stock proof, not a proof of the history order itself. -/
namespace Aperture.Graded.Raw
open Aperture.KB Aperture.Descent Aperture.Bridge
variable {g K d : Nat} (p : Prog g) (ok : p.width ≤ d)

theorem realize (w : Word) (h : valid (runTree p ok false) w = true) :
    ∃ v, Replay (annotate p ok) Graded.start w v :=
  Replay.total (rawStops p ok) h

theorem validReplay {w v : Word} (le : g ≤ K)
    (r : Replay (annotate p ok) Graded.start w v) :
    valid (Graded.cap K d true) v = true :=
  (Code.legalExact K d Graded.start (Graded.accessible (clockStops K d)) v).symm.trans
    (r.legal le)

theorem orderedPrefixes (le : g ≤ K) {w u : Word}
    (a : valid (runTree p ok false) w = true) (c : valid (runTree p ok false) u = true) :
    ∃ v z, Replay (annotate p ok) Graded.start w v ∧
      Replay (annotate p ok) Graded.start u z ∧
      valid (Graded.cap K d true) v = true ∧ valid (Graded.cap K d true) z = true ∧
      before v z = before w u ∧ (List.IsPrefix v z ↔ List.IsPrefix w u) := by
  obtain ⟨v,r⟩ := realize p ok w a
  obtain ⟨z,t⟩ := realize p ok u c
  exact ⟨v,z,r,t,validReplay p ok le r,validReplay p ok le t,r.ordered t,r.prefixExact t⟩

variable (E : Descent.Order)

/-- Bounded expansion on the chronological record-minimum word.
Success includes *every* intervening physical label, even a deterministic one. -/
def attempt (x fuel : Nat) : Option Word :=
  emit (annotate p ok) fuel Graded.start (Records.word E x)

structure Lifted (K : Nat) (f : Nat → Word) : Prop where
  paid : ∀ x n, (f x).length ≤ n → attempt p ok E x n = some (f x)
  unique : ∀ x n v, attempt p ok E x n = some v → v = f x
  valid : ∀ x, KB.valid (Graded.cap K d true) (f x) = true
  ordered : ∀ x y, before (f x) (f y) = true ↔ E.lt x y
  exactPrefix : ∀ x y, List.IsPrefix (f x) (f y) ↔
    List.IsPrefix (Records.word E x) (Records.word E y)
  reflects : ∀ x y, (Code.historyOrder K d).lt (pack (f x)) (pack (f y)) ↔ E.lt x y
  checked : ∀ x y, test (Code.program K d) (pack (f x)) (pack (f y)) =
    if E.lt x y then 1 else 0

theorem lifted (le : g ≤ K) (obs : runTree p ok false = descent E) :
    ∃ f, Lifted p ok E K f := by
  have per (x : Nat) : ∃ v, Replay (annotate p ok) Graded.start (Records.word E x) v :=
    realize p ok _ (obs.symm ▸ Records.validWord E x)
  let f := fun x => Classical.choose (per x)
  have r (x : Nat) : Replay (annotate p ok) Graded.start (Records.word E x) (f x) :=
    Classical.choose_spec (per x)
  have vk (x : Nat) := validReplay p ok le (r x)
  have ord (x y : Nat) : before (f x) (f y) = true ↔ E.lt x y := by
    rw [(r x).ordered (r y), Records.exactOrder]
  have e (x y : Nat) : (Code.historyOrder K d).lt (pack (f x)) (pack (f y)) ↔ E.lt x y := by
    change earlier (Graded.cap K d true) (pack (f x)) (pack (f y)) = true ↔ E.lt x y
    simp [earlier,unpack_pack,vk,ord]
  refine ⟨f,fun x n h => (r x).paid n h,?_,vk,ord,fun x y => (r x).prefixExact (r y),e,?_⟩
  · exact fun x n _ h => (Replay.sound n h).unique (r x)
  · intro x y
    rw [Code.decides]
    simp only [e]

#print axioms orderedPrefixes
#print axioms lifted
end Aperture.Graded.Raw

namespace Aperture.Tier.Source.Target
open Aperture.Descent Aperture.Bridge Aperture.Graded
variable {n K : Nat} (i : Input n) (E : Descent.Order)

theorem embeds (same : ∀ y x, test i.code y x = 1 ↔ E.lt y x)
    (le : (budget i).1 ≤ K) :
    ∃ f, Graded.Raw.Lifted (program i) (fits i) E K f :=
  Graded.Raw.lifted (program i) (fits i) E (Nat.le_trans (Nat.le_of_eq (gradeEq i)) le)
    (orderCap i E same).1

theorem embedsAtLevel (hn : 3 ≤ n)
    (same : ∀ y x, test i.code y x = 1 ↔ E.lt y x) :
    ∃ f, Graded.Raw.Lifted (program i) (fits i) E (n-2) f :=
  embeds i E same ((exactCeiling n hn) ▸ gradeBound i)

/-- No internal proof of the history comparator is a premise here. -/
theorem direct (hn : 3 ≤ n)
    (same : ∀ y x, test i.code y x = if E.lt y x then 1 else 0) :
    ∃ f, Graded.Raw.Lifted (program i) (fits i) E (n-2) f ∧
      ∀ y x, test (Graded.Code.program (n-2) (budget i).2)
        (KB.pack (f y)) (KB.pack (f x)) = test i.code y x := by
  have h (y x) : test i.code y x = 1 ↔ E.lt y x := by
    rw [same]; split <;> simp_all
  obtain ⟨f,r⟩ := embedsAtLevel i E hn h
  exact ⟨f,r,fun y x => (r.checked y x).trans (same y x).symm⟩

#print axioms embeds
#print axioms embedsAtLevel
#print axioms direct
end Aperture.Tier.Source.Target
