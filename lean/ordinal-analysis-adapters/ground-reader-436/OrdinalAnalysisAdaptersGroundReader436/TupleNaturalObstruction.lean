import OrdinalAnalysisAdaptersGroundReader436.RestrictedTupleSchedule
import OrdinalAnalysis.EffectiveComparison
import OrdinalAnalysis.Refutation
/-! A semantic obstruction to any all-edge natural-valued measure,
not merely a failure of one syntactic measure recognizer. -/
set_option autoImplicit false
namespace Ground.Tuple
open Aperture.Bridge Aperture.Batch

/-- Even an arbitrary host function to ℕ cannot decrease on all
actual comparisons of the two-coordinate predicate. -/
theorem noNatMeasure :
    ¬ ∃ μ : Nat→Nat, ∀ y x, before 1 y x → μ y<μ x := by
  rintro ⟨m,down⟩
  have within (n : Nat) : before 1 (encode 0 n) (encode 0 (n+1)) := by
    unfold before
    rw [test_succ,decoded,decoded]
    simp [test_zero]
  have lower (n : Nat) : before 1 (encode 0 n) (encode 1 0) := by
    unfold before
    rw [test_succ,decoded,decoded]
    simp
  have growth (n : Nat) : n≤m (encode 0 n) := by
    induction n with
    | zero=>omega
    | succ n ih=>
      have a:=down _ _ (within n)
      omega
  let N:=m (encode 1 0)
  exact Nat.not_lt_of_ge (growth N) (down _ _ (lower N))

/-- The obstruction occurs on an actual source-accepted input of both
theories, not merely a hypothetically admissible relation. -/
theorem acceptedNoNatMeasure (wkl : Bool) :
    ∃ input : Source.Input, Source.accepted wkl input ∧
      ¬ ∃ μ : Nat→Nat,∀ y x,test input.1 y x=1 → μ y<μ x := by
  obtain ⟨pf,h⟩:=actualTupleSupply wkl 1
  exact ⟨(predicate 1,pf),(Source.exact _ _).mp h,noNatMeasure⟩
#print axioms noNatMeasure
#print axioms acceptedNoNatMeasure
open OrdinalAnalysis OrdinalAnalysis.Adapters
def naturalLabelKey (wkl : Bool) : AdapterKey :=
  ⟨if wkl then "WKL0" else "RCA0", "actual two-coordinate tuple, natural-valued label request", none⟩

def naturalLabelProfile (wkl : Bool) : Profile (naturalLabelKey wkl) (Order Nat) :=
  ⟨⟨fun _=>True,Nat.lt⟩⟩

abbrev NaturalLabelContract (O : Order Nat) :=
  Capability.Reduction.HostDescentLabelExists (fun _ : Nat=>True) (before 1) O

/-- Negative evidence for the exact all-state tuple relation with natural
number target order. This does not refute a label into a larger order. -/
theorem naturalLabelRefuted (wkl : Bool) :
    Refutes (naturalLabelProfile wkl) NaturalLabelContract :=
  refute _ _ (fun ⟨d⟩=>noNatMeasure ⟨d.quote,fun y x h=>d.strict x y trivial trivial h⟩)

scoped instance naturalLabelNoDictionary (wkl : Bool) :
    Refutes (naturalLabelProfile wkl) NaturalLabelContract := naturalLabelRefuted wkl

#print axioms naturalLabelRefuted
end Ground.Tuple
