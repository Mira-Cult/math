import OrdinalAnalysisAdaptersPAClockReflection436.SourceEnvironmentCap
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Signed.Preproof.SourceLeaf
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows Aperture.PRA.Packed.WordIndex
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
/-- Every actual numerical lookup, including an out-of-range lookup,
is bounded by the computed packed-word maximum. -/
theorem envMaxLookup (i e:M):at2 wordGetDPR i e≤ₚenvMax e:=by
  rw [wordGetE]
  apply leTrans (envTailHead _).1
  apply Model.induction (fun j=>envMax (Aperture.PRA.Packed.run tails j e)≤ₚenvMax e)
    (by unfold LEq envMax Aperture.PRA.Packed.run;pra_matrix)
  · rw [runZ];exact leR _
  · intro j ih
    rw [runS]
    unfold at1 tails
    rw [tailE,Equations.proj]
    exact leTrans (envTailHead _).2 ih
#print axioms envMaxLookup
end PALogic.Spec.PA.Signed.Preproof.SourceLeaf
