import OrdinalAnalysis.Justification

/-! # Reflection, numerical growth, and coherent witnesses

The logical strength of a terminating numerical clock need not equal
the proof-theoretic ordinal of its source. Keep reflection fragment,
domination, extension, finite-stage feasibility, and representation
cost separate, with actual nominated semantics. -/
set_option autoImplicit false
namespace OrdinalAnalysis
universe u v w

def UniformReflection {Formula : Type u}
    (provable fragment truth : Formula → Prop) : Prop :=
  ∀ f, fragment f → provable f → truth f

/-- External reflection calibration of a fixed assertion and a specified
sentence fragment. This does not supply an object proof or a proof search
algorithm, nor does it identify a proof-theoretic ordinal. -/
structure Capability.Strength.ReflectionCalibration {Formula : Type u}
    (provable fragment truth : Formula → Prop) (assertion : Prop) : Prop where
  exact : assertion ↔ UniformReflection provable fragment truth

/-- Both literal directions in a nominated base, with the meaning of the
two formulas specified independently. The equivalence is not an assertion
of reflection itself. -/
structure Capability.Justification.ObjectReflectionCalibration
    {Formula : Type u} (B : NamedBase)
    (provable fragment truth : Formula → Prop) (assertion : Prop)
    (baseTruth : B.presentation.Formula → Prop)
    (clockFormula reflectionFormula : B.presentation.Formula) where
  clockMeaning : Capability.Justification.FormulaMeaning baseTruth clockFormula assertion
  reflectionMeaning : Capability.Justification.FormulaMeaning baseTruth reflectionFormula
    (UniformReflection provable fragment truth)
  forward : Capability.Justification.BaseImplication B clockFormula reflectionFormula
  backward : Capability.Justification.BaseImplication B reflectionFormula clockFormula

theorem Capability.Justification.ObjectReflectionCalibration.toHost
    {Formula : Type u} {B : NamedBase}
    {provable fragment truth : Formula → Prop} {assertion : Prop}
    {baseTruth : B.presentation.Formula → Prop}
    {clockFormula reflectionFormula : B.presentation.Formula}
    (H : Capability.Justification.ObjectReflectionCalibration B provable fragment truth assertion
      baseTruth clockFormula reflectionFormula)
    (sound : Capability.Justification.BaseSoundness B baseTruth) :
    Capability.Strength.ReflectionCalibration provable fragment truth assertion :=
  ⟨⟨H.forward.transfer sound H.clockMeaning H.reflectionMeaning,
    H.backward.transfer sound H.reflectionMeaning H.clockMeaning⟩⟩

/-- Eventual pointwise strict domination of actual total mathematical
functions in the specified certified family. Actual execution of these
functions or the clock is a separate realization obligation. -/
structure Capability.Strength.ProvablyTotalDominance {Program : Type u}
    (certified : Program → Prop) (value : Program → Nat → Nat)
    (clock : Nat → Nat) : Prop where
  dominates : ∀ p, certified p → ∃ N, ∀ n, N ≤ n → value p n < clock n

/-- Domination along an unbounded generated sequence of stages, measured
by its actual next value at the previous input. -/
structure Capability.Strength.NextStageDominance {Program : Type u}
    (certified : Program → Prop) (value : Program → Nat → Nat)
    (stage : Nat → Nat) : Prop where
  unbounded : ∀ b, ∃ N, ∀ n, N ≤ n → b ≤ stage n
  dominates : ∀ p, certified p → ∃ N, ∀ n, N ≤ n →
    value p (stage n) < stage (n+1)

def growthStages (step : Nat → Nat) (seed : Nat) : Nat → Nat
  | 0 => seed
  | n+1 => step (growthStages step seed n)

theorem growthStages_lower (step : Nat → Nat) (seed : Nat)
    (increase : ∀ n, n < step n) (n : Nat) :
    n ≤ growthStages step seed n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    change n+1 ≤ step (growthStages step seed n)
    exact Nat.le_trans (Nat.succ_le_succ ih) (increase _)

theorem Capability.Strength.ProvablyTotalDominance.nextStages
    {Program : Type u} {certified : Program → Prop}
    {value : Program → Nat → Nat} {clock : Nat → Nat}
    (H : Capability.Strength.ProvablyTotalDominance certified value clock)
    (step : Nat → Nat) (seed : Nat)
    (bounds : ∀ n, clock n ≤ step n)
    (increase : ∀ n, n < step n) :
    Capability.Strength.NextStageDominance certified value (growthStages step seed) := by
  constructor
  · intro b
    exact ⟨b,fun n hn => Nat.le_trans hn (growthStages_lower step seed increase n)⟩
  · intro p hp
    obtain ⟨N,hN⟩ := H.dominates p hp
    refine ⟨N,fun n hn => ?_⟩
    change value p (growthStages step seed n) < step (growthStages step seed n)
    exact Nat.lt_of_lt_of_le
      (hN _ (Nat.le_trans hn (growthStages_lower step seed increase n)))
      (bounds _)

/-- A progression on a nominated index order and common formula language.
The reflection formula of each predecessor is fixed independently and
its meaning is tied to the specified reflection fragment. Extension and
provability of reflection in later stages are explicit. This is not a
soundness, ordinal-growth or executable proof-code claim. -/
structure Capability.Strength.ReflectionProgression {Index : Type u}
    {Formula : Type v} (before : Index → Index → Prop)
    (provable : Index → Formula → Prop) (fragment truth : Formula → Prop)
    (reflection : Index → Formula) : Prop where
  meaning : ∀ i, truth (reflection i) ↔ UniformReflection (provable i) fragment truth
  monotone : ∀ i j, before i j → ∀ f, provable i f → provable j f
  promotes : ∀ i j, before i j → provable j (reflection i)

/-- Exact provability at designated limits of a progression. This is
not a claim that an arbitrary limit is an effective theory; the index
presentation and proof translation can be supplied separately. -/
structure Capability.Strength.LimitTheoryUnion {Index : Type u}
    {Formula : Type v} (before : Index → Index → Prop)
    (isLimit : Index → Prop) (provable : Index → Formula → Prop) : Prop where
  exact : ∀ i, isLimit i → ∀ f, provable i f ↔
    ∃ j, before j i ∧ provable j f

/-- Strict increase of the nominated ordinary ordinal strengths, not
numerical speed or proof-code size. -/
structure Capability.Calibration.StrictNormGrowth {Index : Type u} {Rank : Type v}
    (before : Index → Index → Prop) (lt : Rank → Rank → Prop)
    (norm : Index → Rank) : Prop where
  strict : ∀ i j, before i j → lt (norm i) (norm j)

/-- A valid object exists at each fixed finite level. No compatibility
or data-producing family is asserted. -/
structure Capability.Strength.StageFeasibility {Candidate : Nat → Type u}
    (valid : ∀ n, Candidate n → Prop) : Prop where
  existsStage : ∀ n, ∃ c, valid n c

/-- A selected compatible family; this actual data need not be recursive.
The interface can be composed with a numerical realization of the family. -/
structure Capability.Strength.StageCoherence {Candidate : Nat → Type u}
    (valid : ∀ n, Candidate n → Prop)
    (compatible : ∀ n, Candidate n → Candidate (n+1) → Prop) where
  select : ∀ n, Candidate n
  legal : ∀ n, valid n (select n)
  coherent : ∀ n, compatible n (select n) (select (n+1))

theorem Capability.Strength.StageCoherence.feasible {Candidate : Nat → Type u}
    {valid : ∀ n, Candidate n → Prop}
    {compatible : ∀ n, Candidate n → Candidate (n+1) → Prop}
    (H : Capability.Strength.StageCoherence valid compatible) :
    Capability.Strength.StageFeasibility valid :=
  ⟨fun n => ⟨H.select n,H.legal n⟩⟩

/-- Exact attained minimum of the specified metric, not a bound or the
minimum of a different encoding. A missing minimum means no witness. -/
structure Capability.Resource.LeastWitnessCost {Stage : Type u} {Candidate : Type v}
    (valid : Stage → Candidate → Prop) (cost : Stage → Candidate → Nat)
    (minimum : Stage → Option Nat) : Prop where
  someExact : ∀ h m, minimum h = some m ↔
    (∃ c, valid h c ∧ cost h c = m) ∧ ∀ c, valid h c → m ≤ cost h c
  noneExact : ∀ h, minimum h = none ↔ ¬ ∃ c, valid h c

/-- Comparison of two presentations of the same nominated witness metric.
Merely equivalent satisfiability is weaker than equality of feasible
cost spectra. No invariance under unspecified changes is asserted. -/
structure Capability.Resource.FeasibleCostEquivalence {Stage : Type u}
    {Left : Type v} {Right : Type w}
    (leftValid : Stage → Left → Prop) (leftCost : Stage → Left → Nat)
    (rightValid : Stage → Right → Prop) (rightCost : Stage → Right → Nat) : Prop where
  exact : ∀ h m, (∃ c, leftValid h c ∧ leftCost h c = m) ↔
    ∃ c, rightValid h c ∧ rightCost h c = m

theorem Capability.Resource.FeasibleCostEquivalence.minimum_eq
    {Stage : Type u} {Left : Type v} {Right : Type w}
    {lv : Stage → Left → Prop} {lc : Stage → Left → Nat}
    {rv : Stage → Right → Prop} {rc : Stage → Right → Nat}
    {lm rm : Stage → Option Nat}
    (H : Capability.Resource.FeasibleCostEquivalence lv lc rv rc)
    (L : Capability.Resource.LeastWitnessCost lv lc lm)
    (R : Capability.Resource.LeastWitnessCost rv rc rm) :
    lm = rm := by
  funext h
  cases hl : lm h with
  | none =>
    have hn := (L.noneExact h).mp hl
    have absent : ¬ ∃ c, rv h c := by
      rintro ⟨c,hc⟩
      obtain ⟨d,hd,_⟩ := (H.exact h (rc h c)).mpr ⟨c,hc,rfl⟩
      exact hn ⟨d,hd⟩
    rw [(R.noneExact h).mpr absent]
  | some m =>
    obtain ⟨attain,lower⟩ := (L.someExact h m).mp hl
    have ht := (H.exact h m).mp attain
    have minBound : ∀ c, rv h c → m ≤ rc h c := by
      intro c hc
      obtain ⟨d,hd,e⟩ := (H.exact h (rc h c)).mpr ⟨c,hc,rfl⟩
      rw [←e]; exact lower _ hd
    rw [(R.someExact h m).mpr ⟨ht,minBound⟩]

end OrdinalAnalysis

#print axioms OrdinalAnalysis.Capability.Justification.ObjectReflectionCalibration.toHost
#print axioms OrdinalAnalysis.Capability.Strength.ProvablyTotalDominance.nextStages
#print axioms OrdinalAnalysis.Capability.Strength.StageCoherence.feasible
#print axioms OrdinalAnalysis.Capability.Resource.FeasibleCostEquivalence.minimum_eq
