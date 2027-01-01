import OrdinalAnalysis.Families
import OrdinalAnalysis.Adapters
import ClockWidthFourExact
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.WidthFour
open OrdinalAnalysis Aperture.Graded
open NativeQuery.TreeOrdinalInterpretation NativeQuery.ClockFiniteLower
open NativeQuery.ClockEarlyOrdinal Ordinal
abbrev StateCode := State Nat Nat

/-- Actual reachable states: no rank or cost appears in admission. -/
inductive Reach (g : Nat) : StateCode → Prop
 | root : Reach g start
 | step {s t : StateCode} : Reach g s → Edge (clock g 4) t s → Reach g t

def family (g : Nat) : RuleFamily Unit StateCode where
 root := fun _ => start
 legal := fun _ => Reach g
 step := fun _ => Edge (clock g 4)

theorem edgeGrade (g : Nat) {s t : StateCode} (h : Edge (clock 0 4) t s) :
    Edge (clock g 4) t s := by
  cases h with
  | move x k op a =>
    have hstep : ∃ b, step (clock 0 4) x k a op = step (clock g 4) x k b op := by
      cases op with
      | wire w z r =>
        cases w with
        | zero =>
          cases a with
          | zero => exact ⟨0,rfl⟩
          | succ a => exact ⟨1,by simp [step,clock,Nat.mod_one]⟩
        | succ w =>
          cases a with
          | zero => exact ⟨0,rfl⟩
          | succ a =>
            cases a with
            | zero => exact ⟨1,rfl⟩
            | succ a =>
              cases a with
              | zero => exact ⟨2,rfl⟩
              | succ a => exact ⟨3,by simp [step,clock,Nat.mod_one]⟩
      | loop n f => cases n <;> exact ⟨a,rfl⟩
      | _ => exact ⟨a,rfl⟩
    obtain ⟨b,e⟩ := hstep
    rw [e]
    exact .move x k op b

theorem reachGrade (g : Nat) {s : StateCode} (h : Reach 0 s) : Reach g s := by
  induction h with
  | root => exact .root
  | step _ h ih => exact .step ih (edgeGrade g h)

theorem actualRestriction : Capability.Reduction.StructuralRestriction (family 1) (family 0) where
 rootSame _ := rfl
 legalSubset _ _ h := reachGrade 1 h
 stepSubset _ _ _ _ _ h := edgeGrade 1 h

theorem reachableAcc (g : Nat) {s : StateCode} (h : Reach g s) :
    Acc (Edge (clock g 4)) s := by
  induction h with
  | root => exact accessible (clockStops g 4)
  | step _ h ih => exact ih.inv h

theorem allLegal (g : Nat) : Capability.Reduction.AllLegalFamily (family g) where
 rootLegal _ := .root
 closed _ _ _ h e := .step h e
 wf i := by
   constructor
   have aux : ∀ s : StateCode, Acc (Edge (clock g 4)) s → ∀ hs : Reach g s, Acc ((family g).lt i) ⟨s,hs⟩ := by
     intro s h
     induction h with
     | intro x h ih =>
       intro hs
       constructor
       intro t ht
       exact ih t.val ht t.property
   intro s
   exact aux s.val (reachableAcc g s.property) s.property

noncomputable def actualRank (i : Unit) (s : (family 0).Carrier i) : Ordinal.{0} :=
  stateRank 0 4 true s.val (reachableAcc 0 s.property)

theorem actualRankRecursion (i : Unit) :
    Capability.Calibration.RankRecursion ((family 0).lt i) (· ≤ ·) (· + 1) (actualRank i) := by
  constructor
  intro s upper
  rcases s with ⟨s,hs⟩
  cases s with
  | blocked =>
    change stateRank 0 4 true .blocked _ ≤ upper ↔ _
    constructor
    · intro _ t h
      rcases t with ⟨t,ht⟩
      change Edge (clock 0 4) t .blocked at h
      cases h
    · intro _
      unfold stateRank
      have a := reachableAcc 0 hs
      change rank (branch (fun op => true || prompt op) .blocked a) ≤ upper
      cases a
      exact bot_le
  | run x k =>
    cases k with
    | nil =>
      constructor
      · intro _ t h
        rcases t with ⟨t,ht⟩
        change Edge (clock 0 4) t (.run x []) at h
        cases h
      · intro _
        change stateRank 0 4 true (.run x []) (reachableAcc 0 hs) ≤ upper
        unfold stateRank
        generalize reachableAcc 0 hs = a
        cases a
        exact bot_le
    | cons o k =>
      let a := reachableAcc 0 hs
      change stateRank 0 4 true (.run x (o::k)) a ≤ upper ↔ _
      unfold stateRank
      rw [unfoldBranch]
      simp only [Bool.true_or,ite_true]
      change (⨆ n : Nat, rank (branch (fun op => true || prompt op)
        (step (clock 0 4) x k n o) (a.inv (.move x k o n))) + 1) ≤ upper ↔ _
      constructor
      · intro h t ht
        obtain ⟨t,ht'⟩ := t
        change Edge (clock 0 4) t (.run x (o::k)) at ht
        cases ht with
        | move _ _ _ n =>
          change rank (branch (fun op => true || prompt op) _ _) + 1 ≤ upper
          exact (Ordinal.le_iSup (fun n : Nat => rank (branch (fun op => true || prompt op)
            (step (clock 0 4) x k n o) (a.inv (.move x k o n))) + 1) n).trans h
      · intro h
        apply Ordinal.iSup_le
        intro n
        exact h ⟨step (clock 0 4) x k n o,.step hs (.move x k o n)⟩ (.move x k o n)

theorem actualRestrictionBenchmark :
    Capability.Calibration.RestrictionBenchmark actualRestriction (allLegal 0)
      (· ≤ ·) (· + 1) actualRank (omega0 ^ omega0) where
 exactRank := actualRankRecursion
 calibration := by
   constructor
   intro upper
   have hr : ∀ i : Unit, actualRank i ⟨(family 0).root i,(allLegal 0).rootLegal i⟩ = omega0^omega0 := by
     intro i
     change rank (cap 0 4 true) = omega0^omega0
     exact gradeZeroWidthFourExact true
   simp only [hr,forall_const]

/-- The selected profile includes the actual two physical rule families,
their admitted-state closure, full physical rank, and independent ordinal. -/
structure BenchmarkTarget where
  large : RuleFamily Unit StateCode
  small : RuleFamily Unit StateCode
  restriction : Capability.Reduction.StructuralRestriction large small
  allLegal : Capability.Reduction.AllLegalFamily small
  rank : (i : Unit) → small.Carrier i → Ordinal.{0}
  benchmark : Ordinal.{0}

abbrev Dictionary (T : BenchmarkTarget) :=
  Capability.Calibration.RestrictionBenchmark T.restriction T.allLegal
    (· ≤ ·) (· + 1) T.rank T.benchmark

noncomputable def profile : Adapters.Profile
    ⟨"Z_2", "grade-zero physical clock at width four (full rank)", none⟩ BenchmarkTarget :=
  ⟨⟨family 1, family 0, actualRestriction, allLegal 0, actualRank, omega0^omega0⟩⟩

noncomputable scoped instance providesBenchmark : Adapters.Provides profile Dictionary :=
  Adapters.provide _ _ actualRestrictionBenchmark

open scoped OrdinalAnalysisAdapters.WidthFour in
noncomputable example : Adapters.Provides profile Dictionary := inferInstance

#print axioms providesBenchmark
#print axioms actualRestriction
#print axioms allLegal
#print axioms actualRankRecursion
#print axioms actualRestrictionBenchmark
end OrdinalAnalysisAdapters.WidthFour
