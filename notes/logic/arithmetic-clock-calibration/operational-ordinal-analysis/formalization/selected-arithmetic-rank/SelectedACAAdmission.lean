import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.ACACofinal
import ModeAcaAdmission
set_option autoImplicit false
namespace SelectedArithmetic
open Z3Source Aperture.Bridge
open OrdinalAnalysisAdaptersSelectedArithmeticSource436
open OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
theorem originalArithGate (a:Fm):ArithmeticCalculusL2.arith a=Subclock.arith a:=by
  induction a with
  | all s body ih | ex s body ih => cases s <;> simp [ArithmeticCalculusL2.arith,Subclock.arith,ih]
  | _ => simp [ArithmeticCalculusL2.arith,Subclock.arith, *]

theorem originalACAGate (pf:Pf):ArithmeticCalculusL2.Scoped.Aca.ACA pf↔Subclock.Deduction.Aca.ACA pf:=by
  induction pf with
  | comp s a => cases s <;> simp [ArithmeticCalculusL2.Scoped.Aca.ACA,Subclock.Deduction.Aca.ACA,originalArithGate]
  | _ => simp [ArithmeticCalculusL2.Scoped.Aca.ACA,Subclock.Deduction.Aca.ACA,originalArithGate, *]

theorem towerOriginalAdmission (j:Nat):∃ pf,Subclock.Deduction.Aca.ACA pf ∧ infer Ctx.z2 pf = some ⟨[],[Aperture.Bridge.WO (Aperture.Formula.formula (towerComparator j))]⟩:=by
  obtain ⟨pf,h,eq⟩:=towerLegacyAdmitted j
  exact ⟨pf,(originalACAGate pf).mp h,eq⟩

#print axioms towerOriginalAdmission
end SelectedArithmetic
