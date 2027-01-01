import OrdinalAnalysisAdaptersPAClockReflection436.ClockMacroBound

/-! Actual finite primitive-recursive shared binder namespaces for the
independent original finite-cut proof templates. The bounds include
every pre-specialization raw formula needed by its parity proof. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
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
variable {M : Type} [Ops M] [Aperture.PRA.Model M] {k : Nat}

theorem baseAtParity (a : M) (ha : OnlyZero a) :
    NormalEqAt (at1 baseOffset a) (at1 (baseForm (.proj 0)) a) (at2 goalPR Z a) := by
  let v := va a
  let o := at1 baseOffset a
  have hb (f : PR 1) (h : f∈baseInputs) : eval f v<ₚo := boundCodesLt _ _ _ h
  have hA : G a<ₚo := by
    have h := hb (raw (.proj 0)) List.mem_cons_self
    rw [rawModel,Equations.proj] at h;exact h
  have hB : G (at1 (baseForm (.proj 0)) a)<ₚo := by
    have q := hb (raw (baseForm (.proj 0))) (List.mem_cons_of_mem _ (List.mem_cons_self))
    rw [rawModel] at q;exact q
  have hg : goalTemplateM a<ₚo := by
    have q := hb (raw (templateCode goalSource (.proj 0))) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
    rw [templateCodeRaw,Equations.proj] at q;exact q
  have hx : varName (va a) 1<ₚo := by
    have q := hb (shiftCode 1 (.proj 0)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
    rw [shiftCodeEval,Equations.proj] at q;exact q
  have hG : G (at2 goalPR Z a)<ₚo := by
    have q := hb (raw (two goalPR .zero (.proj 0))) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
    rw [rawModel,twoE,Equations.zero,Equations.proj] at q
    exact q
  exact ⟨hB,hG,baseNormEq a o ha hA (baseRaw a ▸ hB) hg hx⟩

theorem rightAtParity (j a : M) (ha : OnlyZero a) :
    NormalEqAt (at2 rightOffset j a) (at2 (impRight' (stepForm (.proj 0) (.proj 1))) j a)
      (at2 goalPR (S j) a) := by
  let v := v2 j a
  let o := at2 rightOffset j a
  have hb (f : PR 2) (h : f∈rightInputs) : eval f v<ₚo := boundCodesLt _ _ _ h
  have hA : G a<ₚo := by
    have h := hb (raw (.proj 1)) List.mem_cons_self
    rw [rawModel,Equations.proj] at h;exact h
  have ht : macroAllM stepBodyMacro a<ₚo := by
    have q := hb (raw (macroAllCode stepBodyMacro (.proj 1))) (List.mem_cons_of_mem _ (List.mem_cons_self))
    rw [rawModel,macroAllCode,oneE,Equations.proj] at q;exact q
  have hg : goalTemplateM a<ₚo := by
    have q := hb (raw (templateCode goalSource (.proj 1))) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
    rw [templateCodeRaw,Equations.proj] at q;exact q
  have hx : varName (va a) 1<ₚo := by
    have q := hb (shiftCode 1 (.proj 1)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
    rw [shiftCodeEval,Equations.proj] at q;exact q
  have hp : G (at2 (impRight' (stepForm (.proj 0) (.proj 1))) j a)<ₚo := by
    have q := hb (raw (impRight' (stepForm (.proj 0) (.proj 1)))) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
    rw [rawModel] at q;exact q
  have hq : G (at2 goalPR (S j) a)<ₚo := by
    have q := hb (raw (two goalPR (inc (.proj 0)) (.proj 1))) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))
    rw [rawModel,twoE,incE,Equations.proj,Equations.proj] at q;exact q
  exact ⟨hp,hq,stepRightNormEq j a o ha hA ht hg hx⟩

theorem leftAtParity (j a : M) (ha : OnlyZero a) :
    NormalEqAt (at2 leftOffset j a) (at2 goalPR j (at2 jumpPR (S j) a))
      (at2 (impLeft (stepForm (.proj 0) (.proj 1))) j a) := by
  let v := v2 j a
  let o := at2 leftOffset j a
  let q : PR 2 := two jumpPR (inc (.proj 0)) (.proj 1)
  have eq : eval q v=at2 jumpPR (S j) a := by unfold q; rw [twoE,incE,Equations.proj,Equations.proj];rfl
  have hb (f : PR 2) (h : f∈leftInputs) : eval f v<ₚo := boundCodesLt _ _ _ h
  have hA : G a<ₚo := by
    have h := hb (raw (.proj 1)) List.mem_cons_self
    rw [rawModel,Equations.proj] at h;exact h
  have ht : macroAllM stepBodyMacro a<ₚo := by
    have z := hb (raw (macroAllCode stepBodyMacro (.proj 1))) (List.mem_cons_of_mem _ (List.mem_cons_self))
    rw [rawModel,macroAllCode,oneE,Equations.proj] at z;exact z
  have hj : jumpTemplateM a<ₚo := by
    have z := hb (raw (templateCode jumpSource (.proj 1))) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
    rw [templateCodeRaw,Equations.proj] at z;exact z
  have hi : jumpIntermediateM (S j) a<ₚo := by
    have z := hb (raw (jumpIntermediateCode (inc (.proj 0)) (.proj 1))) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
    rw [jumpIntermediateEval,incE,Equations.proj,Equations.proj] at z;exact z
  have hx0 : varName (va a) 0<ₚo := by
    have z := hb (shiftCode 0 (.proj 1)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
    rw [shiftCodeEval,Equations.proj] at z;exact z
  have hx1 : varName (va a) 1<ₚo := by
    have z := hb (shiftCode 1 (.proj 1)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))
    rw [shiftCodeEval,Equations.proj] at z;exact z
  have hQ : G (at2 jumpPR (S j) a)<ₚo := by
    have z := hb (raw q) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))
    rw [rawModel,eq] at z;exact z
  have hg : goalTemplateM (at2 jumpPR (S j) a)<ₚo := by
    have z := hb (raw (templateCode goalSource q)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))
    rw [templateCodeRaw,eq] at z;exact z
  have hxQ : varName (va (at2 jumpPR (S j) a)) 1<ₚo := by
    have z := hb (shiftCode 1 q) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))
    rw [shiftCodeEval,eq] at z;exact z
  have hp : G (at2 goalPR j (at2 jumpPR (S j) a))<ₚo := by
    have z := hb (raw (two goalPR (.proj 0) q)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))
    rw [rawModel,twoE,Equations.proj,eq] at z;exact z
  have hq : G (at2 (impLeft (stepForm (.proj 0) (.proj 1))) j a)<ₚo := by
    have z := hb (raw (impLeft (stepForm (.proj 0) (.proj 1)))) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))
    rw [rawModel] at z;exact z
  exact ⟨hp,hq,stepLeftNormEq j a o ha hA ht hj hi hx0 hx1 hQ hg hxQ⟩

theorem actualLocalParity : At.LocalParity actualLocalOffsets M where
  jumpClosed j a ha := jumpOnlyZero (S j) a ha
  jumpZeroClosed a ha := jumpOnlyZero Z a ha
  base a ha := baseAtParity a ha
  stepTag j a _ := stepTagExact j a
  stepLeft j a ha := leftAtParity j a ha
  stepRight j a ha := rightAtParity j a ha

#print axioms actualLocalParity
end OrdinalAnalysis.PAReflection.Source
