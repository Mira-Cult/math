import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetMinRelations
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinL2Transfer
import PRAL2Bridge.PRGraphValueCheck

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Model
open Aperture Bridge Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
variable {M:Type}[Ops M][Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

def notLessProgram : PR 2 := eqIf (two rawLess (.proj 0) (.proj 1)) .zero (constant 1) .zero
theorem notLessProgramIff (a b:M):at2 notLessProgram a b=O↔lessM a b=Z:=by
  unfold notLessProgram at2
  rw [eqIfE',twoE,Equations.proj,Equations.proj,Equations.zero,constE]
  change (if lessM a b=Z then O else Z)=O↔_
  by_cases h:lessM a b=Z <;> simp [h,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]

end OrdinalProperties.Goodstein.Model
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code Aperture.PRA
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Model
open Aperture.PRA.Object (Tm Fm)
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem notLessGraph (a b:Term):
    D T Γ (graph notLessProgram (v2 a b) (.num 1))↔D T Γ (graph rawLess (v2 a b) .zero):=by
  let ρ:Nat→Term:=fun i=>if i=0 then a else b
  have va:D T Γ (termGraph (.var 0) ρ a):=(termVar 0 ρ _ Γ).mpr (eqRefl _)
  have vb:D T Γ (termGraph (.var 1) ρ b):=(termVar 1 ρ _ Γ).mpr (eqRefl _)
  have z:D T Γ (termGraph .zero ρ .zero):=termZeroGraph _
  have o:D T Γ (termGraph (.succ .zero) ρ (.num 1)):=termSuccGraph ρ .zero .zero z
  let P:Fm:=.eq (Tm.two notLessProgram (.var 0) (.var 1)) (.succ .zero)
  let Q:Fm:=.eq (Tm.two rawLess (.var 0) (.var 1)) .zero
  have fw:Aperture.PRA.Object.Derives Aperture.PRA.Object.plain [] (.imp P Q):=by
    apply Aperture.PRA.Object.complete
    intro M _ _ _ ν _
    simp only [P,Q,Fm.holds,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
    exact (notLessProgramIff _ _).mp
  have rv:Aperture.PRA.Object.Derives Aperture.PRA.Object.plain [] (.imp Q P):=by
    apply Aperture.PRA.Object.complete
    intro M _ _ _ ν _
    simp only [P,Q,Fm.holds,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
    exact (notLessProgramIff _ _).mpr
  have p:D T Γ (translate ρ P)↔D T Γ (graph notLessProgram (v2 a b) (.num 1)):=
    twoEqRead notLessProgram _ _ _ ρ _ _ _ va vb o
  have q:D T Γ (translate ρ Q)↔D T Γ (graph rawLess (v2 a b) .zero):=
    twoEqRead rawLess _ _ _ ρ _ _ _ va vb z
  have fw':D T [] (.imp (translate ρ P) (translate ρ Q)):=praLiteralTransfer fw ρ
  have rv':D T [] (.imp (translate ρ Q) (translate ρ P)):=praLiteralTransfer rv ρ
  exact ⟨fun h=>q.mp (mp (weaken fw' (by simp)) (p.mpr h)),fun h=>p.mp (mp (weaken rv' (by simp)) (q.mpr h))⟩

#print axioms notLessGraph
end OrdinalProperties.Goodstein.Coded
