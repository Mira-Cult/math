import OrdinalAnalysis.ExactCover
import OrdinalAnalysis.Capability.Calibration
import OrdinalAnalysis.Capability.Notation
import OrdinalAnalysis.Capability.Reduction

/-!
# Transferring rank and notation capabilities

Search terms · order embedding | simulation | child coverage | cofinal restriction |
exact rank map | selector reindexing | rank recursion | cut exhaustion

`OrdinalProperties.Cover` compares two relations by well-founded simulation.
Here we transport that comparison to independent assignments satisfying
`RankRecursion`. Global cofinality transfers monotone suprema. Pointwise
exactness uses a separate local condition at every node.
-/

set_option autoImplicit false
namespace OrdinalAnalysis.OrderTransfer
open OrdinalProperties.Cover
open Capability.Calibration Capability.Notation
universe u v w x y z

section Ranks

variable {A : Type u} {B : Type v} {R : Type w}
  {r : A → A → Prop} {s : B → B → Prop}
  {le : R → R → Prop} {succ : R → R} {f : A → R} {g : B → R}

/-- Interpret a simulation in any common rank algebra with monotone successor. -/
theorem rankOfSimulation (L : RankRecursion r le succ f) (H : RankRecursion s le succ g)
    (wf : WellFounded r)
    (refl : ∀ a, le a a) (trans : ∀ a b c, le a b → le b c → le a c)
    (mono : ∀ a b, le a b → le (succ a) (succ b))
    {a : A} {b : B} (sim : LeRank r s wf a b) : le (f a) (g b) := by
  induction a using wf.induction generalizing b with
  | h a ih =>
    apply (L.exact a _).mpr
    intro t edge
    obtain ⟨u, hu, htu⟩ := unfoldLe.mp sim t edge
    exact trans _ _ _ (mono _ _ (ih t edge htu)) ((H.exact b _).mp (refl _) u hu)

/-- A strict embedding supplies the edge law by
`Capability.Notation.preservation_ofStrictEmbedding`. Reflection and
injectivity are unnecessary for an upper bound. -/
theorem upperOfMap (L : RankRecursion r le succ f) (H : RankRecursion s le succ g)
    (wf : WellFounded r)
    (refl : ∀ a, le a a) (trans : ∀ a b c, le a b → le b c → le a c)
    (mono : ∀ a b, le a b → le (succ a) (succ b))
    {e : A → B} (h : ComparisonPreserved r s e) :
    PointwiseRankUpper le f g e :=
  fun a => rankOfSimulation L H wf refl trans mono (labelUpper e (fun edge => h _ _ edge) a)

/-- Each predecessor of each image must be bounded by the image of a
child. This is Article 1, Proposition 4.3's local coverage hypothesis.
The target relation may branch and need only be transitive. -/
theorem exactOfLocal {D : Type} {d : D → D → Prop} {k : D → R}
    (L : RankRecursion r le succ f) (H : RankRecursion d le succ k)
    (wf : WellFounded r) (wd : WellFounded d)
    (chain : ∀ {a b c}, d a b → d b c → d a c)
    (refl : ∀ a, le a a) (trans : ∀ a b c, le a b → le b c → le a c)
    (mono : ∀ a b, le a b → le (succ a) (succ b))
    {e : A → D} (h : ComparisonPreserved r d e) (coverage : Local (r := r) d e) :
    ExactRankMap le f k e := by
  have both := localToExact (wr := wf) d wd chain e (fun edge => h _ _ edge) coverage
  exact ⟨fun a => ⟨rankOfSimulation L H wf refl trans mono (both a).1,
    rankOfSimulation H L wd refl trans mono (both a).2⟩⟩

/-- Same upper cut after cofinal restriction along a map. The target
family must respect the target comparison, and the new family must
agree pointwise up to mutual rank comparison. -/
theorem cofinalSupremum {e : A → B} (cof : MapCofinal s e)
    (mono : ∀ a b, s a b → le (g a) (g b))
    (trans : ∀ a b c, le a b → le b c → le a c)
    (agree : ExactRankMap le f g e) (top : R) :
    SupremumCalibration le f top ↔ SupremumCalibration le g top := by
  have same (upper : R) : (∀ a, le (f a) upper) ↔ ∀ b, le (g b) upper := by
    constructor
    · intro hf b
      obtain ⟨a, ha⟩ := cof b
      have bound := trans _ _ _ (agree.exact a).backward (hf a)
      rcases ha with rfl | edge
      · exact bound
      · exact trans _ _ _ (mono _ _ edge) bound
    · exact fun hg a => trans _ _ _ (agree.exact a).forward (hg (e a))
  exact ⟨fun c => ⟨fun u => (c.exact u).trans (same u)⟩,
         fun c => ⟨fun u => (c.exact u).trans (same u).symm⟩⟩

end Ranks

section Selection

variable {A : Type u} {B : Type v} {R : Type w} {Program : Type x}
    {f : A → R} {g : B → R} {rank : Program → R}
    {old : (B → Program) → Sort y} {new : (A → Program) → Sort z}

/-- Precompose a selector. A backend must actually realize precomposition,
for instance by composing a numerical selector with a numerical encoding
of the name map. The new selector has exactly this composed function. -/
def reindexSelector {eqv : R → R → Prop}
    (S : ExactRankSelector old g rank eqv)
    (e : A → B) (agree : ∀ a, eqv (f a) (g (e a)))
    (trans : ∀ a b c, eqv a b → eqv b c → eqv a c)
    (compose : ∀ k, old k → new (k ∘ e)) :
    ExactRankSelector new f rank eqv where
  select := S.select ∘ e
  realization := compose _ S.realization
  exact a := trans _ _ _ (agree a) (S.exact (e a))

/-- From an order isomorphism and the two rank recursions, derive the
rank agreement needed by `reindexSelector`. No equality of rank codes
is required. Neither computability nor realizability of the isomorphism
follows from the order laws. -/
def selectorOfIso {O : Order A} {P : Order B}
    {le : R → R → Prop} {succ : R → R}
    {left : O.Carrier → R} {right : P.Carrier → R}
    {src : (P.Carrier → Program) → Sort y} {dst : (O.Carrier → Program) → Sort z}
    (I : OrderIsomorphism O P)
    (L : RankRecursion O.lt le succ left) (H : RankRecursion P.lt le succ right)
    (wf : WellFoundedSpec P) (refl : ∀ a, le a a)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (mono : ∀ a b, le a b → le (succ a) (succ b))
    (S : ExactRankSelector src right rank (RankEquivalence le))
    (compose : ∀ k, src k → dst (k ∘ I.forward.embed)) :
    ExactRankSelector dst left rank (RankEquivalence le) :=
  reindexSelector S I.forward.embed (I.exactRanks L H wf refl trans mono).exact
    (fun _ _ _ a b => ⟨trans _ _ _ a.forward b.forward, trans _ _ _ b.backward a.backward⟩)
    compose

/-- Exact selection covers the requested ranks. To identify the whole
program spectrum one also needs an upper bound for *every* program.
The strict cut must be invariant under the chosen rank equivalence. -/
theorem programCut {lt eqv : R → R → Prop} {top : R}
    (names : CutExhaustion lt eqv g top) (S : ExactRankSelector old g rank eqv)
    (trans : ∀ a b c, eqv a b → eqv b c → eqv a c)
    (closed : ∀ a b, eqv a b → lt b top → lt a top)
    (bound : ∀ p, lt (rank p) top) :
    CutExhaustion lt eqv rank top := by
  constructor
  intro a
  constructor
  · intro h
    obtain ⟨b, hb⟩ := (names.exact a).mp h
    exact ⟨S.select b, trans _ _ _ hb (S.exact b)⟩
  · rintro ⟨p, hp⟩
    exact closed _ _ hp (bound p)

end Selection

/-- Strict descent over legal states pushes forward using the map on
all raw codes. A function on the legal subtype alone need not extend
to invalid states when the target is empty. -/
def descent {A B : Type} {O : Order A} {P : Order B} {State : Type u}
    {valid : State → Prop} {step : State → State → Prop}
    (E : OrderEmbedding O P) (D : DescentSpec valid step O) :
    Capability.Reduction.DescentSpec valid step P where
  quote := E.map ∘ D.quote
  legal s hs := E.legal _ (D.legal s hs)
  strict s t hs ht edge :=
    (E.exact _ _ (D.legal t ht) (D.legal s hs)).mp (D.strict s t hs ht edge)

/-- Lift the entire sequence to a second notation. The exact preimage
of an arbitrary target predecessor is what gives the cofinality proof.
The target's chosen limit predicate must imply the source predicate
at that preimage. -/
def fundamental {A : Type u} {B : Type v} {O : Order A} {P : Order B}
    {lim : O.Carrier → Prop} {lim' : P.Carrier → Prop}
    (I : OrderIsomorphism O P) (F : FundamentalSequence O lim)
    (limits : ∀ a, lim' a → lim (I.inverse a)) :
    FundamentalSequence P lim' where
  sequence a n := I.forward.embed (F.sequence (I.inverse a) n)
  below a n h := by
    have H := (I.forward.exact _ _).mpr (F.below _ n (limits a h))
    rw [I.rightInverse] at H
    exact H
  increasing a m n h mn := (I.forward.exact _ _).mpr (F.increasing _ m n (limits a h) mn)
  cofinal a b ha edge := by
    obtain ⟨n, hn⟩ := F.cofinal _ _ (limits a ha) ((I.inverseExact b a).mpr edge)
    refine ⟨n, ?_⟩
    rw [← I.rightInverse b]
    exact hn.imp (congrArg I.forward.embed) (I.forward.exact _ _).mpr

namespace Doubling

/-- Both presentations have the usual well-order on all natural numbers. -/
def embedding : CofinalEmbedding (fun a b : Nat => a < b) (· < · : Nat → Nat → Prop) where
  strictEmbedding := {
    embed := fun n => 2 * n
    injective := fun _ _ => Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1)
    exact := fun _ _ => ⟨fun h => Nat.lt_of_not_ge
      (fun hge => Nat.not_lt_of_ge (Nat.mul_le_mul_left 2 hge) h),
      fun h => Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos 1)⟩ }
  cofinal b := ⟨b + 1, Or.inr (Nat.le_mul_of_pos_left (b + 1) (Nat.succ_pos 1))⟩

theorem rank : RankRecursion (· < ·) (· ≤ ·) Nat.succ (@id Nat) := by
  constructor
  intro n m
  change n ≤ m ↔ ∀ k : Nat, k < n → k + 1 ≤ m
  constructor
  · exact fun h _ hk => Nat.le_trans hk h
  · intro h
    cases n with
    | zero => exact Nat.zero_le _
    | succ i => exact h i (Nat.lt_succ_self _)

/-- Even with genuine ranks on both sides, global cofinality and
pointwise domination leave a gap at 1. The missing rank rules out a
selector even for host data, hence for every stronger realization. -/
theorem obstruction :
    PointwiseRankUpper (· ≤ ·) id id embedding.strictEmbedding.embed ∧
    ¬ ExactRankMap (· ≤ ·) id id embedding.strictEmbedding.embed ∧
    ∀ backend : (Nat → Nat) → Sort u,
      ¬ Nonempty (ExactRankSelector backend id embedding.strictEmbedding.embed Eq) := by
  refine ⟨upperOfMap rank rank Nat.lt_wfRel.wf Nat.le_refl
    (fun _ _ _ => Nat.le_trans) (fun _ _ => Nat.succ_le_succ)
    (preservation_ofStrictEmbedding embedding.strictEmbedding), ?_, ?_⟩
  · intro h
    exact Nat.not_succ_le_self 1 (h.exact 1).backward
  · rintro _ ⟨S⟩
    have impossible : 1 = 2 * S.select 1 := S.exact 1
    generalize S.select 1 = k at impossible
    cases k with
    | zero => exact Nat.ne_of_lt (Nat.succ_pos 0) impossible.symm
    | succ n => exact Nat.ne_of_lt (Nat.mul_le_mul_left 2 (Nat.succ_pos n)) impossible

end Doubling
end OrdinalAnalysis.OrderTransfer
