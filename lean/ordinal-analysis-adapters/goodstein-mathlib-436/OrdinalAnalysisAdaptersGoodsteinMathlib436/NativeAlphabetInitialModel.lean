import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetMinimumModel

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Model
open Aperture Bridge Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding.Model
variable {M:Type}[Ops M][Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

theorem initialClass (a j e:M)(ad:domainM (S j) a=O)(ae:slot Z a=e):
    ClassCore j Z Z e a:=by
  refine ⟨ad,prefixEmpty _ _,Or.inr ?_⟩
  rw [←ae]
  exact lessIrreflexive _

theorem initialClassDown (a b j e:M)(ad:domainM (S j) a=O)(bc:ClassCore j Z Z e b)
    (lt:lessM a b=O):ClassCore j Z Z e a:=by
  refine ⟨ad,prefixEmpty _ _,?_⟩
  rw [dropZ]
  by_cases an:a=Z
  · exact Or.inl an
  · have bn:b≠Z:=by intro z;rw [z,lessZeroRight] at lt;exact Equations.nz _ lt.symm
    have bb:=bc.2.2
    rw [dropZ] at bb
    have bound:=bb.resolve_left bn
    apply Or.inr
    rcases headLessOrEq a b an bn lt with low|eq
    · have po:=pairOrderM (head a) (head b)
      have ne:head a≠head b:=by intro e;rw [e,lessIrreflexive] at low;exact Equations.nz _ low.symm
      rw [PairOrder,ite_eq_right ne] at po
      rcases po with p|p
      · exact weakLessTrans _ _ _ p.2 bound
      · rw [low] at p;exact False.elim (Equations.nz _ p.1)
    · rw [eq];exact bound

#print axioms initialClass
#print axioms initialClassDown
end OrdinalProperties.Goodstein.Model
