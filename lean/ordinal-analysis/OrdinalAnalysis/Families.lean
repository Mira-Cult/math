import OrdinalAnalysis.Notation

set_option autoImplicit false
namespace OrdinalAnalysis

universe u v w

/-- A family defined independently of source proofs: each index supplies a
root, legal states and a directed relation (child first). This is data;
neither autonomy in a philosophical sense nor termination follows from it. -/
structure RuleFamily (Index : Type u) (State : Type v) where
  root : Index → State
  legal : Index → State → Prop
  step : Index → State → State → Prop

def RuleFamily.Carrier {Index : Type u} {State : Type v}
    (F : RuleFamily Index State) (i : Index) := {s : State // F.legal i s}

def RuleFamily.lt {Index : Type u} {State : Type v}
    (F : RuleFamily Index State) (i : Index) (x y : F.Carrier i) : Prop :=
  F.step i x.val y.val

/-- Includes every legal state, all moves out of it, and every root.
Weaker rooted accessibility is already supplied by Operational. -/
structure Capability.Reduction.AllLegalFamily {Index : Type u} {State : Type v}
    (F : RuleFamily Index State) : Prop where
  rootLegal : ∀ i, F.legal i (F.root i)
  closed : ∀ i s t, F.legal i s → F.step i t s → F.legal i t
  wf : ∀ i, WellFounded (F.lt i)

theorem Capability.Reduction.AllLegalFamily.accessible {Index : Type u} {State : Type v}
    {F : RuleFamily Index State} (H : Capability.Reduction.AllLegalFamily F) (i : Index)
    (s : State) (legal : F.legal i s) : Acc (F.step i) s := by
  let x : F.Carrier i := ⟨s, legal⟩
  suffices h : Acc (F.step i) x.val from h
  induction x using (H.wf i).induction with
  | h x ih =>
      apply Acc.intro
      intro t step
      let y : F.Carrier i := ⟨t, H.closed i x.val t x.property step⟩
      exact ih y step

/-- A fixed numerical resource statistic, with a bound factoring through
it. The bound is not a function of proof identity. -/
structure Capability.Resource.StaticWidth {Proof : Type u}
    (admitted : Proof → Prop) (resource width : Proof → Nat)
    (bound : Nat → Nat) : Prop where
  upper : ∀ p, admitted p → width p ≤ bound (resource p)

/-- Tie source reduction to the selected fixed-width family, including
every specified source step from a legal state, rather than merely one
chosen path. Width is determined before the first reply. -/
structure Capability.Reduction.ResourceReduction {Proof : Type u} {State : Type v}
    (F : RuleFamily Nat State) (admitted : Proof → Prop)
    (resource width : Proof → Nat) (bound : Nat → Nat)
    (launch : Proof → State) (sourceStep : Proof → State → State → Prop) : Prop where
  static : Capability.Resource.StaticWidth admitted resource width bound
  launchLegal : ∀ p, admitted p → F.legal (width p) (launch p)
  includes : ∀ p s t, admitted p → F.legal (width p) s → sourceStep p t s →
    F.step (width p) t s

theorem Capability.Reduction.ResourceReduction.terminates {Proof : Type u} {State : Type v}
    {F : RuleFamily Nat State} {admitted : Proof → Prop}
    {resource width : Proof → Nat} {bound : Nat → Nat}
    {launch : Proof → State} {sourceStep : Proof → State → State → Prop}
    (R : Capability.Reduction.ResourceReduction F admitted resource width bound launch sourceStep)
    (H : Capability.Reduction.AllLegalFamily F) (p : Proof) (hp : admitted p) :
    Acc (sourceStep p) (launch p) := by
  have aux : ∀ s, F.legal (width p) s → Acc (F.step (width p)) s →
      Acc (sourceStep p) s := by
    intro s legal acc
    induction acc with
    | intro x _ ih =>
        apply Acc.intro
        intro y step
        have h := R.includes p x y hp legal step
        exact ih y h (H.closed (width p) x y legal h)
  exact aux (launch p) (R.launchLegal p hp)
    (H.accessible (width p) (launch p) (R.launchLegal p hp))

/-- A restriction of legal states and legal moves of a previously fixed
rule family. It may be specified in syntax alone; no proof checker or
theory is built into this contract. -/
structure Capability.Reduction.StructuralRestriction {Index : Type u} {State : Type v}
    (large small : RuleFamily Index State) : Prop where
  rootSame : ∀ i, small.root i = large.root i
  legalSubset : ∀ i s, small.legal i s → large.legal i s
  stepSubset : ∀ i s t, small.legal i s → small.legal i t →
    small.step i t s → large.step i t s

/-- Exact calibration of a structural restriction against a separately
defined benchmark. The rank recursion ties the rank to every legal move.
Neither the benchmark's independence in a foundational sense nor
the naturalness of the restriction is automatic. -/
structure Capability.Calibration.RestrictionBenchmark {Index : Type u} {State : Type v} {Rank : Type w}
    {large small : RuleFamily Index State} (restriction : Capability.Reduction.StructuralRestriction large small)
    (allLegal : Capability.Reduction.AllLegalFamily small)
    (le : Rank → Rank → Prop) (succ : Rank → Rank)
    (rank : (i : Index) → small.Carrier i → Rank) (benchmark : Rank) : Prop where
  exactRank : ∀ i, Capability.Calibration.RankRecursion (small.lt i) le succ (rank i)
  calibration : SupremumCalibration le
    (fun i => rank i ⟨small.root i, allLegal.rootLegal i⟩) benchmark

end OrdinalAnalysis
