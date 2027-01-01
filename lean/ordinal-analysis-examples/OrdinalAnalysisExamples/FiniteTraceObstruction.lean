import OrdinalAnalysisExamples.ArityDilator

/-! No bounded finite-diagram test can certify the dilator law,
even for the support-normal family with a unique full trace per arity.
The observation relation is the actual finite carrier comparison,
not an arbitrary supplied proxy for the observations. -/
set_option autoImplicit false
set_option warningAsError true

namespace OrdinalAnalysis.ArityDilator
universe u
open Capability.Operator

/-- The reverse numerical order supplies an actual descending branch. -/
def NatOrder.reverse : NatOrder where
  lt a b := b < a
  irrefl := Nat.lt_irrefl
  trans _ _ _ h k := Nat.lt_trans k h
  total a b := by
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem reverse_not_wf : ¬ WellFounded NatOrder.reverse.lt := by
  intro h
  have no : ∀ n, ¬ Acc NatOrder.reverse.lt n := by
    intro n a
    induction a with
    | intro n _ ih =>
      exact ih (n+1) (Nat.lt_succ_self n)
  exact no 0 (h.apply 0)

/-- Identical comparison of every finite input diagram of size at most N.
Terms, maps and supports are the same literal data via changeOrder. -/
def SameFiniteDiagrams (N : Nat) (R S : NatOrder) : Prop :=
  ∀ (m : Nat), m ≤ N →
    ∀ (x y : (obj R (finiteOrder.{u} m)).Carrier),
    (obj R (finiteOrder m)).lt x y ↔
      (obj S (finiteOrder m)).lt (changeOrder R S _ x) (changeOrder R S _ y)

theorem finiteIndistinguishable (N : Nat) :
    SameFiniteDiagrams.{u} N (padded N NatOrder.reverse) NatOrder.natural :=
  fun m hm x y => padded_finiteComparison N NatOrder.reverse m hm x y

theorem goodBaseline :
    Nonempty (DilatorSpec (functor.{u} NatOrder.natural)) :=
  ⟨spec _ Nat.lt_wfRel.wf⟩

theorem badTail (N : Nat) :
    ¬ Nonempty (DilatorSpec (functor.{u} (padded N NatOrder.reverse))) :=
  fun h => reverse_not_wf ((paddedPreservesIff N NatOrder.reverse).mp h)

/-- Every finite observation bound admits a non-dilator with the same
finite diagrams as the actual genuine baseline. -/
theorem noFiniteDiagramTest (N : Nat) (Accept : NatOrder → Prop)
    (locality : ∀ R S, SameFiniteDiagrams.{u} N R S → (Accept R ↔ Accept S))
    (admit : Accept NatOrder.natural) :
    ∃ R, Accept R ∧ ¬ Nonempty (DilatorSpec (functor.{u} R)) :=
  ⟨padded N NatOrder.reverse,
    (locality _ _ (finiteIndistinguishable N)).mpr admit, badTail N⟩

/-- Even input-dependent observation bounds cannot give a sound complete
positive certifier: any particular accepting finite transcript on the
baseline has some finite bound N. -/
theorem noFinitePositiveCertifier
    (Accept : NatOrder → Prop)
    (finitePositive : Accept NatOrder.natural →
      ∃ N, ∀ R, SameFiniteDiagrams.{u} N R NatOrder.natural → Accept R)
    (sound : ∀ R, Accept R → Nonempty (DilatorSpec (functor.{u} R))) :
    ¬ Accept NatOrder.natural := by
  intro h
  obtain ⟨N,hN⟩ := finitePositive h
  exact badTail N (sound _ (hN _ (finiteIndistinguishable N)))

end OrdinalAnalysis.ArityDilator

#print axioms OrdinalAnalysis.ArityDilator.reverse_not_wf
#print axioms OrdinalAnalysis.ArityDilator.noFiniteDiagramTest
#print axioms OrdinalAnalysis.ArityDilator.noFinitePositiveCertifier
