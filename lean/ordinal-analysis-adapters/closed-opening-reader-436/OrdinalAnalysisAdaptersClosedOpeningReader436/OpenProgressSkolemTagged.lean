import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemNodes
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemGuards
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
open Aperture.Bridge Aperture.PRA UniformHenkin PRSource
open Aperture.PRA.Packed
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressSkolemTagged : Ops M := modelOps parity s
local instance instModelOpenProgressSkolemTagged : Model M := modelPRA parity s

theorem bankChildRead (i k : Nat) (tests : List Formula) (X : M→Prop) (ρ : Nat→M) :
    s.evalWith ES HE i X (bankChild i tests k) ρ ↔
    ∃ j : Fin tests.length,s.evalWith ES HE i X
      (treeChild i (k+j.val) (Prenex.convert tests[j].neg)) ρ := by
  induction tests generalizing k with
  | nil=>simp [bankChild,Seed.evalWith]
  | cons t ts ih =>
    rw [bankChild,Seed.evalWith,ih]
    constructor
    · rintro (ht|⟨j,hj⟩)
      · exact ⟨⟨0,by simp⟩,by simpa using ht⟩
      · refine ⟨⟨j.val+1,by simp⟩,?_⟩
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hj
    · rintro ⟨j,hj⟩
      rcases j with ⟨j,h⟩
      cases j with
      | zero=>exact Or.inl (by simpa using hj)
      | succ j=>
        refine Or.inr ⟨⟨j,by simp at h; omega⟩,?_⟩
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hj

theorem childTagParent (i k : Nat) (p : Prenex.Form) (X : M→Prop) (ρ : Nat→M)
    (h : s.evalWith ES HE i X (treeChild i k p) ρ) :
    Aperture.PRA.Packed.F (ρ 1)=lit k := by
  have h' := (treeChildRead parity s i k p X ρ).1 h
  have h0 : (Aperture.PRA.O : M)=Aperture.PRA.eval (childShapePR k) (vec2 parity s (ρ 0) (ρ 1)) := by
    rw [modelOne]
    exact h'.1
  have hc := (childShapeRead k _).1 h0.symm
  exact hc.2.1

theorem bankChildFixed (i k : Nat) (tests : List Formula) (j : Fin tests.length)
    (X : M→Prop) (ρ : Nat→M) (tag : Aperture.PRA.Packed.F (ρ 1)=lit (k+j.val)) :
    s.evalWith ES HE i X (bankChild i tests k) ρ ↔
    s.evalWith ES HE i X (treeChild i (k+j.val) (Prenex.convert tests[j].neg)) ρ := by
  rw [bankChildRead]
  constructor
  · rintro ⟨q,hq⟩
    have htag := childTagParent parity s _ _ _ _ _ hq
    have hqj : q=j := Fin.ext (by
      have he := litInjective _ _ (htag.symm.trans tag)
      omega)
    subst q
    exact hq
  · intro h
    exact ⟨j,h⟩

#print axioms bankChildRead
#print axioms bankChildFixed
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
