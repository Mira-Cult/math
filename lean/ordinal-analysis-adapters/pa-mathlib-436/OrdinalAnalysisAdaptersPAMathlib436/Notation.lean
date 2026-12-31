import OrdinalAnalysisAdaptersPAMathlib436.Interpretation
import OrdinalAnalysisAdaptersPA436.Cutoffs

/-! Exact ordinary ordinal interval and operations for the original PA CNF notation. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersPAMathlib436
open OrdinalAnalysis OrdinalAnalysisAdaptersPA436
open BeeperPA.Ordinal BeeperPA.Ordinal.Coding
open _root_.Ordinal
open scoped _root_.Ordinal

def interval (o : Ordinal.{0}) : Order Ordinal.{0} where
  legal a := a < o
  before a b := a < b

noncomputable def e0Iso :
    Capability.Notation.OrderIsomorphism e0Notation.order (interval ε₀) where
  forward :=
    { embed := fun a => ⟨a.val.value,RawE0.value_lt_epsilon a.val⟩
      injective := by
        intro a b h
        apply Subtype.ext
        exact RawE0.value_injective _ _ a.property b.property (congrArg Subtype.val h)
      exact := fun a b => (RawE0.compare_cnf _ _ a.property b.property).symm }
  inverse := fun a => ⟨Classical.choose (RawE0.complete a.val a.property),
    (Classical.choose_spec (RawE0.complete a.val a.property)).1⟩
  leftInverse a := by
    apply Subtype.ext
    exact RawE0.value_injective _ _ (Classical.choose_spec (RawE0.complete a.val.value (RawE0.value_lt_epsilon a.val))).1
      a.property (Classical.choose_spec (RawE0.complete a.val.value (RawE0.value_lt_epsilon a.val))).2
  rightInverse a := by
    apply Subtype.ext
    exact (Classical.choose_spec (RawE0.complete a.val a.property)).2

noncomputable def cutIso (bound : RawE0) (hb : bound.isCNF=true) :
    Capability.Notation.OrderIsomorphism (cutNotation bound).order (interval bound.value) where
  forward :=
    { embed := fun a => ⟨a.val.value,(RawE0.compare_cnf _ _ a.property.1 hb).1 a.property.2⟩
      injective := by
        intro a b h
        apply Subtype.ext
        exact RawE0.value_injective _ _ a.property.1 b.property.1 (congrArg Subtype.val h)
      exact := fun a b => (RawE0.compare_cnf _ _ a.property.1 b.property.1).symm }
  inverse := fun a => by
    let h := RawE0.complete a.val (a.property.trans (RawE0.value_lt_epsilon bound))
    let expr := Classical.choose h
    have h' := Classical.choose_spec h
    exact ⟨expr,h'.1,(RawE0.compare_cnf _ _ h'.1 hb).2 (h'.2.symm ▸ a.property)⟩
  leftInverse a := by
    apply Subtype.ext
    exact RawE0.value_injective _ _ (Classical.choose_spec (RawE0.complete a.val.value
      (((RawE0.compare_cnf _ _ a.property.1 hb).1 a.property.2).trans
        (RawE0.value_lt_epsilon bound)))).1 a.property.1
      (Classical.choose_spec (RawE0.complete a.val.value
      (((RawE0.compare_cnf _ _ a.property.1 hb).1 a.property.2).trans
        (RawE0.value_lt_epsilon bound)))).2
  rightInverse a := by
    apply Subtype.ext
    exact (Classical.choose_spec (RawE0.complete a.val (a.property.trans (RawE0.value_lt_epsilon bound)))).2

theorem tower_value (n : Nat) : (tower n).value = (fun o : Ordinal.{0} => ω ^ o)^[n] 1 := by
  induction n with
  | zero => simp [tower,RawE0.value]
  | succ n ih =>
    simp [tower,RawE0.value,ih,Function.iterate_succ_apply']

theorem omegaOmega_value : (tower 2).value = ω ^ ω := by
  simp [tower,RawE0.value]

noncomputable def omegaOmegaIso :
    Capability.Notation.OrderIsomorphism (cutNotation (tower 2)).order (interval (ω ^ ω)) :=
  omegaOmega_value ▸ cutIso (tower 2) (tower_cnf 2)

noncomputable def towerIso (n : Nat) :
    Capability.Notation.OrderIsomorphism (cutNotation (tower n)).order
      (interval ((fun o : Ordinal.{0} => ω ^ o)^[n] 1)) :=
  tower_value n ▸ cutIso (tower n) (tower_cnf n)

def addOperation : Capability.Notation.NotationOperation e0Order
    (fun a => a.val.value)
    (fun p : E0 × E0 => p.1.val.value+p.2.val.value)
    (fun _ => True) where
  compute p := some (E0.add p.1 p.2)
  exactDomain _ := Iff.intro (fun _ => trivial) (fun _ => rfl)
  exactValue p a h := by
    have eq := Option.some.inj h
    subst a
    exact RawE0.rawAdd_value _ _ p.1.property p.2.property

def omegaPowOperation : Capability.Notation.NotationOperation e0Order
    (fun a => a.val.value)
    (fun p : E0 => ω ^ p.val.value) (fun _ => True) where
  compute p := some (E0.omegaPow p)
  exactDomain _ := Iff.intro (fun _ => trivial) (fun _ => rfl)
  exactValue p a h := by
    have eq := Option.some.inj h
    subst a
    simp [E0.omegaPow,RawE0.value]

open OrdinalAnalysis.Adapters

noncomputable instance e0ProvidesIso : Provides e0Profile
    (fun N => Capability.Notation.OrderIsomorphism N.order (interval ε₀)) :=
  provide _ _ e0Iso

noncomputable instance aca0ProvidesIso : Provides aca0Profile
    (fun N => Capability.Notation.OrderIsomorphism N.order (interval ε₀)) :=
  provide _ _ e0Iso

noncomputable instance rca0ProvidesIso : Provides rca0Profile
    (fun N => Capability.Notation.OrderIsomorphism N.order (interval (ω ^ ω))) :=
  provide _ _ omegaOmegaIso

noncomputable instance wkl0ProvidesIso : Provides wkl0Profile
    (fun N => Capability.Notation.OrderIsomorphism N.order (interval (ω ^ ω))) :=
  provide _ _ omegaOmegaIso

noncomputable instance towerProvidesIso (n : Nat) : Provides (towerProfile n)
    (fun N => Capability.Notation.OrderIsomorphism N.order
      (interval ((fun o : Ordinal.{0} => ω ^ o)^[n+1] 1))) :=
  provide _ _ (towerIso (n+1))

#print axioms e0Iso
#print axioms cutIso
#print axioms omegaOmegaIso
#print axioms towerIso
#print axioms addOperation
#print axioms omegaPowOperation
end OrdinalAnalysisAdaptersPAMathlib436
