import OrdinalAnalysisAdaptersPASchematic436.GraphProofCompiler
import OrdinalAnalysisAdaptersPAModel436.AgreementRosterProof
import PRALogic.ModelAutomation.ParametricRoster
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

/-- A literal source atom asserting the value of environment entry i is
the actual source term u. The index is a numeral, not a variable name. -/
def lookupGraph (o i e u:PR k):PR k:=
  graphTemplate wordGetDPR o (Fin.cases (numeralAt i) (fun _=>e)) u

theorem lookupGraphValid (o i e u:PR k)(v:Fin k→M)
    (he:VTerm (eval e v))(hu:VTerm (eval u v)):
    VForm (eval (lookupGraph o i e u) v):=by
  unfold lookupGraph
  apply graphTemplateValid
  · intro j;refine Fin.cases ?_ (fun q=>?_) j
    · exact numeralAtValid i v
    · exact he
  · exact hu

def agreementRowFormula : PR 2 :=
  let i:PR 2:=.proj 0
  let param:PR 2:=.proj 1
  lookupGraph (one first param) i (one second param) (mkVar i)
def agreementRow : PR 2 := Aperture.Code.pair agreementRowFormula .zero
def agreementRows : PR 2 := rowTable agreementRow
def agreementFormula : PR 2 :=
  one first (two rosterCompile (.proj 0) (Aperture.Code.pair .zero (two agreementRows (.proj 0) (.proj 1))))
def agreementProject : PR 3 :=
  let n:PR 3:=.proj 0
  let param:PR 3:=.proj 1
  let i:PR 3:=.proj 2
  two rosterProject n (Aperture.Code.pair (Aperture.Code.pair .zero (two agreementRows n param))
    (sub (one pred n) i))

theorem agreementRowRead (o e i:M):
    F (at2 agreementRow i (pairN o e))=at2 agreementRowFormula i (pairN o e) := by
  unfold agreementRow at2
  rw [pairE,fstPair]

theorem agreementRowValid (o e i:M)(he:VTerm e):
    VForm (at2 agreementRowFormula i (pairN o e)) := by
  unfold agreementRowFormula at2
  apply lookupGraphValid
  · rw [oneE,Equations.proj,gE];change VTerm (G (pairN o e));rw [sndPair];exact he
  · exact validVar _ _

theorem agreementRowsValid (o e n:M)(he:VTerm e):
    ∀ j:M,j<ₚ n→VForm (F (at2 wordGetDPR j (at2 agreementRows n (pairN o e)))) := by
  intro j hj
  unfold agreementRows
  rw [rowAt _ _ _ _ hj,agreementRowRead]
  exact agreementRowValid o e _ he

theorem agreementFormulaRead (n a:M):
    at2 agreementFormula n a=rosterFormula Z (at2 agreementRows n a) n := by
  unfold agreementFormula at2
  rw [oneE,twoE,Equations.proj,pairE,Equations.zero,twoE,Equations.proj,Equations.proj,fE]
  rfl

theorem agreementFormulaValid (o e n:M)(he:VTerm e):
    VForm (at2 agreementFormula n (pairN o e)) := by
  rw [agreementFormulaRead]
  apply rosterFormulaValid
  exact agreementRowsValid o e n he

/-- Literal source certificate projecting the agreement at an arbitrary
in-model source-variable index. The conjunction itself is generated,
not assumed or represented as a semantic predicate. -/
theorem agreementProjectValid (o e n i:M)(hi:i<ₚ n)(he:VTerm e):
    VProof (at3 agreementProject n (pairN o e) i)
      (at2 (mkImp (.proj 0) (.proj 1)) (at2 agreementFormula n (pairN o e))
        (at2 agreementRowFormula i (pairN o e))) := by
  have hh:=rosterProjectValid Z (at2 agreementRows n (pairN o e)) n (P n⊖ₚ i)
    (reverseIndex n i hi).1 (agreementRowsValid o e n he)
  rw [←agreementFormulaRead] at hh
  unfold agreementRows at hh
  rw [rowAtReverse _ _ _ _ hi,agreementRowRead] at hh
  unfold agreementProject at3
  rw [twoE,Equations.proj,pairE,pairE,Equations.zero,twoE,Equations.proj,Equations.proj,subE,oneE,Equations.proj,Equations.proj]
  exact hh
#print axioms agreementProjectValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
