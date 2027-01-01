import ArchivePATowerRaw
import ArchivePAAdmitted

/-! The cofinal family is admitted by the original first-order source
checker, and compiles by the actual original selected-policy reader
compiler, with a finite source induction-recipe cap. -/
set_option autoImplicit false
namespace Subclock.FiniteType.Extract.PAFirstOrder
open OrdinalAnalysisAdaptersSelectedArithmeticSource436
open Subclock.FiniteType.Extract
open ArithmeticCalculusL2

theorem towerPAAdmitted (j:Nat):
    ∃ l pf,FirstOrderInput l (towerComparator j) pf:=by
  obtain ⟨pf,h,hs⟩:=towerRawPA j
  obtain ⟨l,hl⟩:=firstOnlyCap 0 2 pf h
  exact ⟨l,pf,hl,by rwa [←rawSentenceExact]⟩

theorem towerPACompilerSuccess (j:Nat):
    ∃ (l : Nat) (pf : Z3Source.Pf) (r:Reader (some l) (towerComparator j)),
      compileFirstOrderChecked l (towerComparator j) pf=some r := by
  obtain ⟨l,pf,h⟩:=towerPAAdmitted j
  have hs: (compileFirstOrderChecked l (towerComparator j) pf).isSome=true:=
    (compileFirstOrderChecked_spec l _ pf).mpr h
  cases e:compileFirstOrderChecked l (towerComparator j) pf with
  | none=>simp [e] at hs
  | some r=>exact ⟨l,pf,r,e⟩

#print axioms towerPAAdmitted
#print axioms towerPACompilerSuccess
end Subclock.FiniteType.Extract.PAFirstOrder
