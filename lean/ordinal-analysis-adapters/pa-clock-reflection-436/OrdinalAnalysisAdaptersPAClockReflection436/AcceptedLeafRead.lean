import OrdinalAnalysisAdaptersPAClockReflection436.SourceRowInversion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Course Aperture.PRA.Packed.WordIndex
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
/-- Shared original-source leaf inversion. `hrule` is a definitional
identity for the chosen original rule, not an additional acceptance
assumption; all dynamic guards follow from the admitted certificate. -/
theorem acceptedLeafRead (d f:M)(h:VProof d f)(tag n:Nat)(ht:tag<19)(htag:F (G d)=lit tag)
    (gs:List (PR 2))(p:PR 2)(hrule:rule tag=checked n gs (constant 1) p):
    let w:=G (G d)
    let s:=at1 (tablePR step) (pairN (lit tag) w)
    at1 wordLengthPR w=lit n ∧
    (∀g∈gs,eval g (vec (pairN (lit tag) w) s)≠Z) ∧
    at1 rows (pairN (lit tag) w)=pairN (F d) (G f):=by
  obtain ⟨hd,hr,hf⟩:=proofRead h
  let w:=G (G d)
  have dw:pairN (lit tag) w=G d:=by rw [←htag];exact decodePair _
  let s:=at1 (tablePR step) (pairN (lit tag) w)
  have er:eval (rule tag) (vec (pairN (lit tag) w) s)=pairN (F d) (G f):=by
    dsimp [s];rw [←rawRowRuleModel tag ht,dw,hr]
  have ok:eval (rule tag) (vec (pairN (lit tag) w) s)≠Z:=by
    intro z
    have e':=congrArg F (er.symm.trans z);rw [fstPair,fstZ] at e';exact hd e'
  rw [hrule] at ok
  obtain ⟨len,guards,_⟩:=checkedRawRead tag n w s gs _ p ok
  exact ⟨len,guards,by rw [dw,hr]⟩
#print axioms acceptedLeafRead
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
