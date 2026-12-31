import OrdinalAnalysisAdaptersAggregate436.Syntax
import OrderPotentialSubstitution

set_option autoImplicit false
namespace NativeLongAsk
namespace OrderFormation
open OrderPotential

/-- Actual implementation of potential indexed sum, using only the
ordinary indexed sum and the numeral dictionary adapter. -/
def sumPotential : Term :=
  .lam (.arr (potential CN) I)
    (.app (.var 6) (.lam CN (.app (.var 1) (numLift (.var 0)))))

theorem cnKinded (Δ : List Kind) : Kinded Δ CN .star :=
  .all (.arr (.arr (.var rfl) (.var rfl)) (.arr (.var rfl) (.var rfl)))

theorem sumPotentialTyped :
    Typed [.star] primitiveContext sumPotential (potential (.arr (.arr CN I) I)) := by
  unfold sumPotential
  exact .lam (.arr (potentialKinded (cnKinded _)) (.var rfl))
    (.app (.var rfl) (.lam (cnKinded _)
      (.app (.var rfl) (numLiftTyped (.var rfl)))))

theorem sumPotentialPure : Pure sumPotential :=
  .lam (.app (.var _) (.lam (.app (.var _) (numLiftPure (.var _)))))

def substitutePrimitives : Nat → Term
  | 5 => sumPotential
  | 6 => .var 2
  | i => .var i

theorem primitivesTyped (i : Nat) (a : Ty)
    (h : (targetContext ⟨[.star],primitiveContext,I⟩)[i]? = some a) :
    Typed [.star] primitiveContext (substitutePrimitives i) a := by
  have hi : i < 7 := by
    have hn := (List.getElem?_eq_some_iff.mp h).choose
    exact hn
  have he : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [targetContext, primitiveContext, dictContext, potential, dict, I] at h
    subst a
  · exact .var rfl
  · exact .var rfl
  · exact .var rfl
  · exact .var rfl
  · exact .var rfl
  · exact sumPotentialTyped
  · exact .var rfl

theorem primitivesPure (i : Nat) : Pure (substitutePrimitives i) := by
  unfold substitutePrimitives
  split
  · exact sumPotentialPure
  · exact .var 2
  · exact .var _

/-- Remove all potential-specific primitive placeholders from a root
aggregate. Its resulting term uses only the original ordinary order
operations. -/
def ordinaryTerm (t : Term) : Term := t.sub substitutePrimitives

theorem ordinaryTermTyped {t : Term}
    (h : Typed [.star] (targetContext ⟨[.star],primitiveContext,I⟩) t I) :
    Typed [.star] primitiveContext (ordinaryTerm t) I :=
  typedSub h substitutePrimitives primitivesTyped

theorem ordinaryTermPure {t : Term} (h : Pure t) : Pure (ordinaryTerm t) :=
  pureSub h substitutePrimitives primitivesPure

/-- The actual closed stage after replacing its potential primitives
and opaque-order dictionary by ordinary operator constructions. -/
def ordinaryStage (g b : Nat) : Option Term :=
  (stageTerm g b).map ordinaryTerm

theorem ordinaryStageTyped {g b : Nat} {t : Term}
    (h : ordinaryStage g b = some t) : Typed [.star] primitiveContext t I ∧ Pure t := by
  unfold ordinaryStage at h
  cases e : stageTerm g b with
  | none => simp [e] at h
  | some p =>
    simp [e] at h
    subst t
    obtain ⟨ht,hp⟩ := stageTyped e
    exact ⟨ordinaryTermTyped ht,ordinaryTermPure hp⟩

#print axioms ordinaryStageTyped
#print axioms sumPotentialTyped
#print axioms ordinaryTermTyped
end OrderFormation
end NativeLongAsk
