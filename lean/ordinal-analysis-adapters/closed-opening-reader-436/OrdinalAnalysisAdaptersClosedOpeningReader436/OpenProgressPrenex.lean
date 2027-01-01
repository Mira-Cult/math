import ParameterFreeReaders.BuchholzIDPrenexSemantics
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressModelRows

/-! The intrinsic prenex theorem specialized to the actual ordinary
ID quotient Henkin model used by uniform progress extraction. The
distinguished free arithmetic predicate and arbitrary row predicates
keep their original interpretation. -/
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.UniformHenkin.Seed
variable {V : Type} {B : Bank} {truth : V→Nat→List Nat→Bool}
variable (s : Seed B truth) (eq : Nat)
variable (hEq : ∀ v x y,truth v eq [x,y]=true ↔ x=y)
noncomputable section

def prenexSemantics : Prenex.Semantics (s.Carrier eq hEq) where
  witness := s.zero eq hEq
  holds := s.Eval eq hEq
  conjunction := s.evalConj eq hEq
  disjunction := s.evalDisj eq hEq
  universal := s.evalAll eq hEq
  existential := s.evalEx eq hEq
  renameLaw := s.evalRename eq hEq

/-- Literal original formula truth iff truth of its reconstructed
prenex form, for every assignment in the arbitrary quotient model.
No restriction is imposed on which arithmetic or row symbols occur. -/
theorem evalPrenex (a : Formula) (ρ : Nat→s.Carrier eq hEq) :
    s.Eval eq hEq a ρ ↔ s.Eval eq hEq (Prenex.convert a).formula ρ :=
  (Prenex.convertSound (s.prenexSemantics eq hEq) a ρ).symm

/-- Renaming the variables in a numerical term just reindexes its
assignment, even at arbitrary (possibly nonstandard) model values. -/
theorem termValueRename (t : NTerm) (f : Nat→Nat) (ρ : Nat→s.Carrier eq hEq) :
    s.termValue eq hEq (t.rename f) ρ = s.termValue eq hEq t (ρ∘f) := by
  unfold termValue
  rw [NTerm.rename_subst]
  rfl

/-- This law also holds when one row is interpreted by an arbitrary
new predicate, not necessarily the predicate already in the Henkin
diagram. It is the distinguished-oracle reading used for leastness. -/
theorem evalWithRename (i : Nat) (X : s.Carrier eq hEq→Prop)
    (a : Formula) (f : Nat→Nat) (ρ : Nat→s.Carrier eq hEq) :
    s.evalWith eq hEq i X (a.rename f) ρ ↔ s.evalWith eq hEq i X a (ρ∘f) := by
  induction a generalizing f ρ with
  | arith sym args b =>
    simp [Formula.rename,evalWith,List.map_map,Function.comp_def,s.termValueRename]
  | row j t b => simp [Formula.rename,evalWith,s.termValueRename]
  | conj a b ha hb | disj a b ha hb =>
    simp [Formula.rename,evalWith,ha,hb]
  | all a h =>
    rw [Formula.rename,evalWith,evalWith]
    apply forall_congr'
    intro x
    rw [h]
    have e : bindEnv x ρ ∘ renLift f = bindEnv x (ρ∘f) := by
      funext n
      cases n <;> rfl
    rw [e]
  | ex a h =>
    rw [Formula.rename,evalWith,evalWith]
    apply exists_congr
    intro x
    rw [h]
    have e : bindEnv x ρ ∘ renLift f = bindEnv x (ρ∘f) := by
      funext n
      cases n <;> rfl
    rw [e]

def prenexWithSemantics (i : Nat) (X : s.Carrier eq hEq→Prop) :
    Prenex.Semantics (s.Carrier eq hEq) where
  witness := s.zero eq hEq
  holds := s.evalWith eq hEq i X
  conjunction := fun _ _ _=>Iff.rfl
  disjunction := fun _ _ _=>Iff.rfl
  universal := fun _ _=>Iff.rfl
  existential := fun _ _=>Iff.rfl
  renameLaw := s.evalWithRename eq hEq i X

theorem evalWithPrenex (i : Nat) (X : s.Carrier eq hEq→Prop)
    (a : Formula) (ρ : Nat→s.Carrier eq hEq) :
    s.evalWith eq hEq i X a ρ ↔
      s.evalWith eq hEq i X (Prenex.convert a).formula ρ :=
  (Prenex.convertSound (s.prenexWithSemantics eq hEq i X) a ρ).symm

#print axioms evalPrenex
#print axioms evalWithRename
#print axioms evalWithPrenex
end
end ParameterFreeReaders.Buchholz.ID.UniformHenkin.Seed
