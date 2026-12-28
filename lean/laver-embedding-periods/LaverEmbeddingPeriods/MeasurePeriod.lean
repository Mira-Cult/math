import LaverEmbeddingPeriods.UltraRanges
import LaverEmbeddingPeriods.UltraShift
import LaverEmbeddingPeriods.RelativeCap

/-! From a normal fine measure concentrating on an increasing sequence
of order types to an actual Laver period. All ordinary background
size bounds are explicit; no input embedding or target is supplied. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative.Power
universe u v w

variable {V : Type u} {m : Rel V} {H : V → V} {B M a b κ τ S T : V}
    {U : (Points m τ → Prop) → Prop} {c : Rep m B (Points m τ) → V}

open LaverTools.FiniteLD.Doubling
open Binary

theorem Dominates.openEnd {J : Type w} (bound : Dominates m S J) (i : J) :
    OpenEnd m S := by
  intro x xs
  obtain ⟨b,bs,h⟩ := bound (fun _ => x) (fun _ => xs)
  exact ⟨b,bs,h i⟩

theorem nested (os : Ordinal m S) (r : Nat → V) (n : Nat) (top : m (r n) S)
    (up : ∀ i, i<n → m (r i) (r (i+1))) : ∀ i, i≤n → m (r i) S := by
  induction n with
  | zero =>
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    exact top
  | succ n ih =>
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|q
    · exact top
    · exact ih (os.1 _ top _ (up n (Nat.lt_succ_self n)))
        (fun j hj => up j (Nat.lt_succ_of_lt hj)) i (Nat.le_of_lt_succ q)

/-- The large-cardinal data, with a weaker live ordinal condition in
place of the full cardinality requirements; the concentration condition
still uses a *single simultaneous* large set on the full power set. -/
def Chain (m : Rel V) (n : Nat) (r : Nat → V)
    (W : (Points m (r n) → Prop) → Prop) :=
  (∀ i, i<n → m (r i) (r (i+1))) ∧
  (∃ b, m b (r 0) ∧ Live m b) ∧ Measure m (r 0) (r n) W ∧
  W (fun x => ∀ i, i<n → Window m (r i) (r (i+1)) x.val)

/-- S bounds τ-indexed ranks. T bounds ranks indexed by all
representatives, not just objects that happen to reside in H(S). -/
def SizedMeasure (n : Nat) : Prop :=
  ∃ (X : Type u) (e : Rel X) (d : X → X → X) (L : X → X) (σ μ : X)
    (r : Nat → X) (W : (Points e (r n) → Prop) → Prop),
    WellFounded e ∧ Ext e ∧ Double e d ∧ Intersect e ∧
    Ranks e L μ ∧ Ordinal e μ ∧ e σ μ ∧ e (r n) σ ∧
    Dominates e σ (Idx e (r n)) ∧
    Dominates e μ (Rep e (L σ) (Points e (r n))) ∧
    Chain e n r W

theorem SizedMeasure.embedding {n : Nat} (A : SizedMeasure.{u} n) (pos : 0<n) :
    RangeEmbedding.{u} n := by
  obtain ⟨X,e,d,L,σ,μ,r,W,wf,ext,dbl,sep,k,ot,st,top,bd,big,up,un,h,fib⟩ := A
  have os := ot.child st
  have low := nested os r n top up
  have lt := proper os r n low up
  have lim := bd.openEnd ⟨_,lt 0 pos⟩
  have ranks := k.cut ot st
  have src := ranks.trans os
  have small := ranks.contains os wf
  have z := low 0 (Nat.zero_le _)
  let base : Idx e (L σ) := ⟨r 0,small _ z⟩
  have high := big.openEnd (fun _ => base)
  have cc := h.countable wf (os.child z) un
  have rel := well (B:=L σ) wf h.toUltra cc
  obtain ⟨N,nt,p,read⟩ := collapse rel (big.room k ot high sep)
    (k.separate sep) ⟨L σ,k.1.above st⟩
  have q := read.laws h.toUltra ext src base rel
  have E := q.elementary h.toUltra base
  have cap := h.ranges q (bd.room ranks os lim sep) (ranks.separate sep) base
  have fixed := h.fixed q base wf ext src base.property (os.child z)
  have next (i : Nat) (hi : i<n) : embed p base (r i)=r (i+1) := by
    have ilow := low i (Nat.le_of_lt hi)
    have nextlow := low (i+1) hi
    have sub : Sub e (r (i+1)) (r n) := by
      rcases Nat.eq_or_lt_of_le hi with eq|le
      · change i+1=n at eq
        rw [eq]
        exact incl _
      · exact (os.child top).1 _ (lt _ le)
    exact h.shift q base wf ext src (os.child ilow) (os.child nextlow)
      (small _ ilow) sub (h.up fib (fun _ t => t i hi))
  have moved : embed p base (r 0)≠r 0 := by
    intro eq
    have jump := up 0 pos
    rw [←next 0 pos,eq] at jump
    exact no_self wf _ jump
  exact ⟨X,e,d,L,σ,μ,N,embed p base,r,wf,ext,dbl,sep,k,ot,st,lim,
    q.trans,(k.trans ot) _ nt,E,low,next,moved,fixed,cap⟩

theorem SizedMeasure.amplify {ℓ : Nat} (A : SizedMeasure.{u} (ℓ+1)) :
    ∃ n, 1 ≤ n ∧ 2^g ℓ ≤ (firstPhase n).period :=
  (A.embedding (Nat.zero_lt_succ ℓ)).amplify

theorem measure_unbounded
    (cofinal : ∀ k : Nat, ∃ ℓ, k≤ℓ ∧ SizedMeasure.{u} (ℓ+1)) :
    ∀ k : Nat, ∃ n, 1 ≤ n ∧ 2^k ≤ (firstPhase n).period := by
  apply relative_unbounded.{u}
  intro k
  obtain ⟨l,kl,h⟩ := cofinal k
  exact ⟨l,kl,h.embedding (Nat.zero_lt_succ _)⟩

#print axioms SizedMeasure.embedding
#print axioms SizedMeasure.amplify
#print axioms measure_unbounded
#print SizedMeasure
#print Chain
#check SizedMeasure.embedding
#check SizedMeasure.amplify
#check measure_unbounded

end LaverCopy.Traces.Cumulative.Power
