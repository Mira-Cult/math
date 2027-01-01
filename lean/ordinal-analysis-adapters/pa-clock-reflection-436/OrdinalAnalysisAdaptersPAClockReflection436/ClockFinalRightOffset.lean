import OrdinalAnalysisAdaptersPAClockReflection436.ClockFinalRight
import OrdinalAnalysisAdaptersPAClockReflection436.ClockMacroBound

/-! A concrete primitive-recursive common namespace for the last
source-to-reflection-body alpha transport. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
namespace OrdinalAnalysis.PAReflection.Source
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open OrdinalAnalysis.PAReflection.Source.At
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]

def finalRightInputs : List (PR 1) :=
  [raw dummy,raw (macroAllCode finalBodyMacro dummy),raw finalRightPR,raw haltCodePR,
    constant (formCode haltLiteral),constant 2]
def finalRightOffset : PR 1 := boundCodes finalRightInputs

theorem finalRightAtParity (n:M):NormalEqAt (at1 finalRightOffset n) (at1 finalRightPR n) (at1 haltCodePR n) := by
  let o:=at1 finalRightOffset n
  let v:=va n
  have hb (f:PR 1)(h:f∈finalRightInputs):eval f v<ₚo:=boundCodesLt _ _ _ h
  have ha:G (dummyM n)<ₚo:=by
    have h:=hb (raw dummy) (List.mem_cons_self)
    rw [rawModel] at h;exact h
  have ht:macroAllM finalBodyMacro (dummyM n)<ₚo:=by
    have h:=hb (raw (macroAllCode finalBodyMacro dummy)) (List.mem_cons_of_mem _ (List.mem_cons_self))
    rw [rawModel,macroAllCode,oneE] at h;exact h
  have hh:(lit (formCode haltLiteral):M)<ₚo:=by
    have h:=hb (constant (formCode haltLiteral)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
    rw [constE] at h;exact h
  have hx:(lit 2:M)<ₚo:=by
    have h:=hb (constant 2) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))
    rw [constE] at h;exact h
  refine ⟨?_,?_,finalRightNormEq n o ha ht hh hx⟩
  · have h:=hb (raw finalRightPR) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
    rw [rawModel] at h;exact h
  · have h:=hb (raw haltCodePR) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
    rw [rawModel] at h;exact h

#print axioms finalRightAtParity
end OrdinalAnalysis.PAReflection.Source
