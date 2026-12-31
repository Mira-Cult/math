import OrdinalAnalysisAdaptersBuchholzPi11436.CutParity

/-! Full standard semantics of the fixed-cut sentence, independently of
its derivation. No appeal to the already-proved ambient ordinal bound
is needed for this equivalence. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.Named
open L2Logic.L2 PALogic.Spec.PA

theorem cutFormulaFullMeaning (m k : Nat) (a : Env) (s : IndexEnv (Nat→Prop)) :
    (cutFormula m k).holdsIndexed (fun S : Nat→Prop=>S) a s ↔
      WellFounded (fun u t : {t : Nat // cutDomain m k t}=>cutLess u.val t.val) := by
  rw [cutFormulaExact]
  constructor
  · intro h
    constructor
    intro t
    have h' := h (fun v=>∀ hv:cutDomain m k v,Acc (fun u t : {t : Nat // cutDomain m k t}=>cutLess u.val t.val) ⟨v,hv⟩)
    apply h' _ t.val t.property t.property
    intro v hv ih hV
    constructor
    intro u hu
    exact ih u.val hu u.property u.property
  · intro h S hp t ht
    let f : {t : Nat // cutDomain m k t}→Prop:=fun x=>S x.val
    have g : ∀ t, f t := by
      intro t
      apply h.induction t
      intro v ih
      apply hp v.val v.property
      intro u hu hU
      exact ih ⟨u,hU⟩ hu
    exact g ⟨t,ht⟩

#print axioms cutFormulaFullMeaning
end ParameterFreeReaders.ObjectID.Named
