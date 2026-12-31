import OrdinalAnalysisAdaptersAggregate436.CPSAskRuntime
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis

/-- Composition of actual closure-renaming bisimulations. This allows
two different closures with extra unused environment fields to share
one minimal representative without requiring identical environments. -/
inductive ValueEquiv : Value → Value → Prop where
  | refl (a : Value) : ValueEquiv a a
  | forward {a b : Value} : RenVal a b → ValueEquiv a b
  | backward {a b : Value} : RenVal a b → ValueEquiv b a
  | trans {a b c : Value} : ValueEquiv a b → ValueEquiv b c → ValueEquiv a c

theorem ValueEquiv.symm {a b : Value} (h : ValueEquiv a b) : ValueEquiv b a := by
  induction h with
  | refl => exact .refl _
  | forward h => exact .backward h
  | backward h => exact .forward h
  | trans _ _ ia ib => exact .trans ib ia

theorem Apply.functionEquiv {f g a r : Value}
    (e : ValueEquiv f g) (h : Apply f a r) :
    ∃ s, Apply g a s ∧ ValueEquiv r s := by
  induction e generalizing r with
  | refl => exact ⟨r,h,.refl _⟩
  | forward e =>
    obtain ⟨s,hs,rs⟩ := h.forward (.app e (.refl _))
    exact ⟨s,hs,.forward rs⟩
  | backward e =>
    obtain ⟨s,hs,rs⟩ := h.backward (.app e (.refl _))
    exact ⟨s,hs,.backward rs⟩
  | trans _ _ ia ib =>
    obtain ⟨s,hs,rs⟩ := ia h
    obtain ⟨u,hu,su⟩ := ib hs
    exact ⟨u,hu,.trans rs su⟩

theorem Apply.argumentEquiv {f a b r : Value}
    (e : ValueEquiv a b) (h : Apply f a r) :
    ∃ s, Apply f b s ∧ ValueEquiv r s := by
  induction e generalizing r with
  | refl => exact ⟨r,h,.refl _⟩
  | forward e =>
    obtain ⟨s,hs,rs⟩ := h.forward (.app (.refl _) e)
    exact ⟨s,hs,.forward rs⟩
  | backward e =>
    obtain ⟨s,hs,rs⟩ := h.backward (.app (.refl _) e)
    exact ⟨s,hs,.backward rs⟩
  | trans _ _ ia ib =>
    obtain ⟨s,hs,rs⟩ := ia h
    obtain ⟨u,hu,su⟩ := ib hs
    exact ⟨u,hu,.trans rs su⟩

theorem Apply.transport {f g a b r : Value} (ef : ValueEquiv f g) (ea : ValueEquiv a b)
    (h : Apply f a r) : ∃ s, Apply g b s ∧ ValueEquiv r s := by
  obtain ⟨s,hs,rs⟩ := Apply.functionEquiv ef h
  obtain ⟨u,hu,su⟩ := Apply.argumentEquiv ea hs
  exact ⟨u,hu,.trans rs su⟩

theorem Specialize.transport {f g r : Value} (e : ValueEquiv f g) (h : Specialize f r) :
    ∃ s, Specialize g s ∧ ValueEquiv r s := by
  induction e generalizing r with
  | refl => exact ⟨r,h,.refl _⟩
  | forward e =>
    obtain ⟨s,hs,rs⟩ := h.forward (.spec e)
    exact ⟨s,hs,.forward rs⟩
  | backward e =>
    obtain ⟨s,hs,rs⟩ := h.backward (.spec e)
    exact ⟨s,hs,.backward rs⟩
  | trans _ _ ia ib =>
    obtain ⟨s,hs,rs⟩ := ia h
    obtain ⟨u,hu,su⟩ := ib hs
    exact ⟨u,hu,.trans rs su⟩

theorem ValueEquiv.meaning {a b : Value} (e : ValueEquiv a b) {A : RelationalOrder.{0}}
    (h : Meaning a A) : Meaning b A := by
  induction e with
  | refl => exact h
  | forward e => exact h.forward e
  | backward e => exact h.backward e
  | trans _ _ ia ib => exact ib (ia h)

theorem ValueEquiv.admits {a b : Value} (e : ValueEquiv a b) {x : Address}
    (h : Admits a x) : Admits b x := by
  induction e with
  | refl => exact h
  | forward e => exact h.forward e
  | backward e => exact h.backward e
  | trans _ _ ia ib => exact ib (ia h)

#print axioms Apply.transport
#print axioms ValueEquiv.meaning
#print axioms ValueEquiv.admits
end NativeLongAsk.OrderSemantic