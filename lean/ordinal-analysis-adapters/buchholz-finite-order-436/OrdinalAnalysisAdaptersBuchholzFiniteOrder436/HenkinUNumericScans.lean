import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinRelativeNumericScan
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinUParameter
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open ClassicalBuchholz.FullObject.Compare
open ClassicalBuchholz.FullNumeric.ModelSyntax (node nodeArg nodeTail)
open Aperture.PRA (at2 at3)
open scoped Aperture.PRA.Packed
noncomputable section
variable {B : Base}
namespace Literal

def zeroTag : PR 2 := Aperture.Code.chooseZero (.proj 1) (Aperture.Code.inc .zero) .zero
def nzTag : PR 2 := Aperture.Code.chooseZero (.proj 1) .zero (Aperture.Code.inc .zero)
def geTag : PR 2 := Aperture.Code.chooseZero (.proj 1) .zero (Aperture.Code.ltIf (.proj 1) (.proj 0) .zero (Aperture.Code.inc .zero))
def gtTag : PR 2 := Aperture.Code.ltIf (.proj 0) (.proj 1) (Aperture.Code.inc .zero) .zero

def generatorPR : PR 3 := ClassicalBuchholz.RelativeNumeric.scanPR geTag geTag (.proj 1)
def externalPR : PR 3 := ClassicalBuchholz.RelativeNumeric.scanPR zeroTag nzTag (.proj 1)
def boundPR : PR 3 := ClassicalBuchholz.RelativeNumeric.scanPR gtTag nzTag (.proj 0)

theorem zeroTagExact (i j : Q B) : j=0↔at2 zeroTag i j=Aperture.PRA.O := by
  rw [show (Aperture.PRA.O : Q B)=S 0 by unfold Aperture.PRA.O;rw [succExact,zeroExact]]
  change j=0 ↔ two zeroTag i j=S 0
  unfold zeroTag two
  simp only [choose,evProj,slot1,evInc,evZero]
  by_cases h:j=0 <;> simp [h,Ne.symm (S_ne_zero (0:Q B))]

theorem nzTagExact (i j : Q B) : j≠0↔at2 nzTag i j=Aperture.PRA.O := by
  rw [show (Aperture.PRA.O : Q B)=S 0 by unfold Aperture.PRA.O;rw [succExact,zeroExact]]
  change j≠0 ↔ two nzTag i j=S 0
  unfold nzTag two
  simp only [choose,evProj,slot1,evInc,evZero]
  by_cases h:j=0 <;> simp [h,Ne.symm (S_ne_zero (0:Q B))]

theorem geTagExact (i j : Q B) : (j≠0∧i≤j)↔at2 geTag i j=Aperture.PRA.O := by
  rw [show (Aperture.PRA.O : Q B)=S 0 by unfold Aperture.PRA.O;rw [succExact,zeroExact]]
  change (j≠0∧i≤j) ↔ two geTag i j=S 0
  unfold geTag two
  simp only [choose,ltIf,evProj,slot0,slot1,evInc,evZero]
  by_cases h:j=0
  · simp [h,Ne.symm (S_ne_zero (0:Q B))]
  · by_cases e : j < i
    · have hno : ¬(i≤j) := fun v=>Numerics.not_lt v e
      simp [h,e,hno,Ne.symm (S_ne_zero (0:Q B))]
    · have le:i≤j := (Numerics.dichotomy i j).resolve_right e
      simp [h,e,le]

theorem gtTagExact (i j : Q B) : i<j↔at2 gtTag i j=Aperture.PRA.O := by
  rw [show (Aperture.PRA.O : Q B)=S 0 by unfold Aperture.PRA.O;rw [succExact,zeroExact]]
  change i<j ↔ two gtTag i j=S 0
  unfold gtTag two
  simp only [ltIf,evProj,slot0,slot1,evInc,evZero]
  by_cases h : i < j <;> simp [h,Ne.symm (S_ne_zero (0:Q B))]

theorem generatorExact (T : ExposureTables B) (w i q : Q B) :
    T.gen i w q↔at3 generatorPR w i q=Aperture.PRA.O :=
  T.genTable.exactPR geTag geTag (.proj 1) geTagExact geTagExact (fun j a=>by change a=two (.proj 1) j a;rw [two,evProj];rfl) w i q

theorem externalExact (E : (extSpec B).Scan) (w q : Q B) :
    ExtSupport.external E w q↔at3 externalPR w 0 q=Aperture.PRA.O :=
  E.exactPR zeroTag nzTag (.proj 1) zeroTagExact nzTagExact (fun j a=>by change a=two (.proj 1) j a;rw [two,evProj];rfl) w 0 q

theorem boundExact (K : (boundSpec B).Scan) (w i q : Q B) :
    K.contains i w q↔at3 boundPR w i q=Aperture.PRA.O :=
  K.exactPR gtTag nzTag (.proj 0) gtTagExact nzTagExact (fun j a=>by change j=two (.proj 0) j a;rw [two,evProj];rfl) w i q

theorem genBound (T : ExposureTables B) {w i q : Q B} (h : T.gen i w q) : q<w :=
  T.genTable.valueBound (fun _ j a t _=> (packedLT _ _).mp (nodeArg j a t)) w i q h
theorem extBound (E : (extSpec B).Scan) {w q : Q B} (h : ExtSupport.external E w q) : q<w :=
  E.valueBound (fun _ j a t _=> (packedLT _ _).mp (nodeArg j a t)) w 0 q h
theorem tagBound (K : (boundSpec B).Scan) {w i q : Q B} (h : K.contains i w q) : q<w :=
  K.valueBound (fun _ j a t _=> (packedLT _ _).mp
    (Aperture.PRA.Packed.leSucc (Aperture.PRA.Packed.fstSmall j (Aperture.PRA.Packed.pairN a t)))) w i q h

#print axioms generatorExact
#print axioms externalExact
#print axioms boundExact
#print axioms genBound
end Literal
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder

