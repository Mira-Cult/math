import OrdinalAnalysisAdaptersPAClockReflection436.ClockMacroOffsets

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace OrdinalAnalysis.PAReflection.Source
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Schematic.Numeric
open OrdinalAnalysis.PAReflection.Source.At
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]

theorem finalLeftAtParity (n : M) :
    NormalEqAt (at1 finalLeftOffset n) (at2 goalPR (S (S (S n))) (at1 missingPR n))
      (at1 finalLeftPR n) := by
  let v := va n
  let o := at1 finalLeftOffset n
  let a : PR 1 := dummy
  let q : PR 1 := missingPR
  have hAeq : eval a v=dummyM n := rfl
  have hQeq : eval q v=at1 missingPR n := rfl
  have hb (f : PR 1) (h : f∈finalLeftInputs) : eval f v<ₚo := boundCodesLt _ _ _ h
  have hA : G (dummyM n)<ₚo := by
    have z := hb (raw a) List.mem_cons_self
    rw [rawModel,hAeq] at z;exact z
  have ht : macroAllM finalBodyMacro (dummyM n)<ₚo := by
    have z := hb (raw (macroAllCode finalBodyMacro a)) (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [rawModel,macroAllCode,oneE,hAeq] at z;exact z
  have hm : missingTemplateM n<ₚo := by
    have z := hb (raw (templateCode missingSource a)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [templateCodeRaw,hAeq] at z;exact z
  have hi : missingIntermediateM n<ₚo := by
    have z := hb (raw (missingIntermediateCode (.proj 0) a)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    rw [show a=dummy from rfl,show v=va n from rfl,missingIntermediateEval] at z;exact z
  have hx0 : varName (va (dummyM n)) 0<ₚo := by
    have z := hb (shiftCode 0 a) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    rw [shiftCodeEval,hAeq] at z;exact z
  have hx1 : varName (va (dummyM n)) 1<ₚo := by
    have z := hb (shiftCode 1 a) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    rw [shiftCodeEval,hAeq] at z;exact z
  have hQ : G (at1 missingPR n)<ₚo := by
    have z := hb (raw q) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    rw [rawModel,hQeq] at z;exact z
  have hg : goalTemplateM (at1 missingPR n)<ₚo := by
    have z := hb (raw (templateCode goalSource q)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
    rw [templateCodeRaw,hQeq] at z;exact z
  have hxQ : varName (va (at1 missingPR n)) 1<ₚo := by
    have z := hb (shiftCode 1 q) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
    rw [shiftCodeEval,hQeq] at z;exact z
  have hp : G (at2 goalPR (S (S (S n))) (at1 missingPR n))<ₚo := by
    have z := hb (raw (two goalPR (inc (inc (inc (.proj 0)))) q)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
    rw [rawModel,twoE,incE,incE,incE,Equations.proj,hQeq] at z;exact z
  have hq : G (at1 finalLeftPR n)<ₚo := by
    have z := hb (raw finalLeftPR) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
    rw [rawModel] at z;exact z
  exact ⟨hp,hq,finalLeftNormEq n o hA ht hm hi hx0 hx1 hQ hg hxQ⟩

#print axioms finalLeftAtParity
end OrdinalAnalysis.PAReflection.Source
