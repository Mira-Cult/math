import OrdinalAnalysisAdaptersPRA436
import FiniteOrderCollapsingArithmetic.ClockNativeChecker

/-! The actual numerical checker, compiler and raw strict comparator form
a neutral literal object-PRA descent dictionary. Legality is proved by
the stronger source theorem but is not required by this particular dictionary. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersCollapseArithmetic436.CanonicalPRA
open OrdinalAnalysis OrdinalAnalysis.Adapters
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Object
open FiniteTrace.ClockNative.Raw
open FiniteTrace.ClockNative.Raw.Source
open FiniteTrace.ClockNative.Raw.Checker

private def antecedent (q : PR 1) : Fm :=
  .eq (.one q (.var 0)) (.succ .zero)

private def stepFormula (c f : PR 2) : Fm :=
  .eq (.two c (.two f (.var 0) (.succ (.var 1)))
              (.two f (.var 0) (.var 1))) (.succ .zero)

private def legalFormula (v : PR 1) (f : PR 2) : Fm :=
  .eq (.one v (.two f (.var 0) (.var 1))) (.succ .zero)

private theorem readAntecedent {M : Type} [Ops M] (q : PR 1) (ν : Nat → M) :
    (antecedent q).holds ν ↔ at1 q (ν 0) = O := by
  simp only [antecedent,Fm.holds,Tm.valOne,Tm.valSucc,Tm.valZero,Tm.val]
  rfl

private theorem readStep {M : Type} [Ops M] (c f : PR 2) (ν : Nat → M) :
    (stepFormula c f).holds ν ↔
      at2 c (at2 f (ν 0) (S (ν 1))) (at2 f (ν 0) (ν 1)) = O := by
  simp only [stepFormula,Fm.holds,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  rfl

private theorem projectStep {M : Type} [Ops M] (q v : PR 1) (c f : PR 2)
    (ν : Nat → M)
    (h : (.imp (antecedent q) (.conj (legalFormula v f) (stepFormula c f)) : Fm).holds ν) :
    (.imp (antecedent q) (stepFormula c f) : Fm).holds ν := by
  simp only [Fm.holds] at h ⊢
  intro ok
  exact ((Fm.holdsConj ν _ _).mp (h ok)).2

def strictFormula (k : PR 1) : Fm :=
  .imp (antecedent (checker k)) (stepFormula strictCode (sourceCollapsePR (launch k)))

theorem literalStrict (k : PR 1) : Derives plain [] (strictFormula k) := by
  apply complete
  intro M o m h ν a
  have d := sound (collapse k) h ν a
  exact projectStep (checker k) legalCode strictCode (sourceCollapsePR (launch k)) ν d

def truth (p : Fm) : Prop := ∀ ν : Nat → Nat, p.holds ν

def accept (k : PR 1) (n : Nat) : Bool := decide (at1 (checker k) n = O)
def mark (k : PR 1) (p n : Nat) : Nat := at2 (sourceCollapsePR (launch k)) p n
def before (a b : Nat) : Bool := decide (at2 strictCode a b = O)

/-- Formula semantics, independent of any derivation or its soundness. -/
theorem localTruth (k : PR 1) (ν : Nat → Nat) :
    (strictFormula k).holds ν ↔
      (accept k (ν 0)=true → before (mark k (ν 0) (ν 1+1)) (mark k (ν 0) (ν 1))=true) := by
  change (Fm.imp (antecedent (checker k))
    (stepFormula strictCode (sourceCollapsePR (launch k)))).holds ν ↔ _
  rw [Fm.holds,readAntecedent,readStep]
  constructor
  · intro h ok
    apply decide_eq_true
    exact h (of_decide_eq_true ok)
  · intro h ok
    exact of_decide_eq_true (h (decide_eq_true ok))

theorem strictMeaning (k : PR 1) :
    Capability.Justification.FormulaMeaning truth (strictFormula k)
      (∀ p n, accept k p = true → before (mark k p (n+1)) (mark k p n) = true) := by
  constructor
  constructor
  · intro h p n ok
    let ν : Nat → Nat := extend p (extend n (fun _ => 0))
    exact (localTruth k ν).mp (h ν) ok
  · intro h ν
    exact (localTruth k ν).mpr (h (ν 0) (ν 1))

theorem arithmeticDescent (k : PR 1) :
    Capability.Justification.LiteralArithmeticDescent
      OrdinalAnalysisAdaptersPRA436.presentation (strictFormula k) truth
      (accept k) (mark k) before :=
  ⟨strictMeaning k,literalStrict k⟩

def descentKey : AdapterKey := ⟨"finite-order arithmetic","canonical clock-native raw collapse descent",none⟩
def descentProfile (k : PR 1) : Profile descentKey (PR 1) := ⟨k⟩
abbrev DescentDictionary (k : PR 1) :=
  Capability.Justification.LiteralArithmeticDescent
    OrdinalAnalysisAdaptersPRA436.presentation (strictFormula k) truth
    (accept k) (mark k) before
instance descentProvides (k : PR 1) : Provides (descentProfile k) DescentDictionary :=
  provide _ _ (arithmeticDescent k)

#print axioms descentProvides
#print axioms literalStrict
#print axioms localTruth
#print axioms strictMeaning
#print axioms arithmeticDescent
end OrdinalAnalysisAdaptersCollapseArithmetic436.CanonicalPRA
