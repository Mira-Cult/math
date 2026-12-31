import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetRosterTools
import PRAL2Bridge.PRProjectedContradiction

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Model
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}
theorem emptyRefinementReject (q p k e j m r a w:Term)
    (qc:D T Γ (graph classProgram (args5 q p k e j) (.num 1)))
    (ql:D T Γ (graph liveProgram (v2 k q) (.num 1)))
    (qe:D T Γ (graph slotProgram (v2 k q) e))
    (qm:D T Γ (graph countProgram (args3 k q e) m))
    (kr:D T Γ (graph plus (v2 m k) r))
    (ac:D T Γ (graph classProgram (args5 a p k e j) (.num 1)))
    (aw:D T Γ (graph countProgram (args3 k a e) w))
    (amin:D T Γ (graph leProgram (v2 m w) (.num 1)))
    (empty:D T Γ (graph liveFalseProgram (v2 r q) (.num 1)))
    (lt:D T Γ (graph rawLess (v2 a q) (.num 1)))
    (goal:L2Logic.L2.Form): D T Γ goal:=by
  let P_qc:=projected (n:=9) classProgram (args5 0 1 2 3 4)
  let P_ql:=projected (n:=9) liveProgram (v2 2 0)
  let P_qe:=projectedValueCheck (n:=9) slotProgram (v2 2 0) 3
  let P_qm:=projectedValueCheck (n:=9) countProgram (args3 2 0 3) 5
  let P_kr:=projectedValueCheck (n:=9) plus (v2 5 2) 6
  let P_ac:=projected (n:=9) classProgram (args5 7 1 2 3 4)
  let P_aw:=projectedValueCheck (n:=9) countProgram (args3 2 7 3) 8
  let P_amin:=projected (n:=9) leProgram (v2 5 8)
  let P_empty:=projected (n:=9) liveFalseProgram (v2 6 0)
  let P_lt:=projected (n:=9) rawLess (v2 7 0)
  let ts:=(args9 q p k e j m r a w)
  exact projectedRosterFalse [P_qc,P_ql,P_qe,P_qm,P_kr,P_ac,P_aw,P_amin,P_empty,P_lt]
    (by
      intro M _ _ xs h
      have h_qc:= (projectedClassModel xs 0 1 2 3 4).mp (h P_qc (by simp))
      have t_ql:=h P_ql (by simp)
      dsimp [P_ql] at t_ql;rw [projected2Value] at t_ql
      have h_ql:=(liveProgramIff (xs 2) (xs 0)).mp t_ql
      have h_qe:=(projectedValue2Model slotProgram xs 2 0 3).mp (h P_qe (by simp))
      rw [slotProgramEq] at h_qe
      have h_qm:=(projectedValue3Model countProgram xs 2 0 3 5).mp (h P_qm (by simp))
      rw [countProgramEq] at h_qm
      have h_kr:=(projectedValue2Model plus xs 5 2 6).mp (h P_kr (by simp))
      change (xs 2)⊕ₚ(xs 5)=(xs 6) at h_kr
      have h_ac:= (projectedClassModel xs 7 1 2 3 4).mp (h P_ac (by simp))
      have h_aw:=(projectedValue3Model countProgram xs 2 7 3 8).mp (h P_aw (by simp))
      rw [countProgramEq] at h_aw
      have t_amin:=h P_amin (by simp)
      dsimp [P_amin] at t_amin;rw [projected2Value] at t_amin
      have h_amin:=(leProgramIff (xs 5) (xs 8)).mp t_amin
      have t_empty:=h P_empty (by simp)
      dsimp [P_empty] at t_empty;rw [projected2Value] at t_empty
      have h_empty:=(liveFalseIff (xs 6) (xs 0)).mp t_empty
      have t_lt:=h P_lt (by simp)
      dsimp [P_lt] at t_lt;rw [projected2Value] at t_lt
      have h_lt:=t_lt
      rw [←h_kr] at h_empty
      exact emptyRefinementImpossible _ _ _ _ _ _ _ h_qc h_ac h_ql h_qe h_qm.symm (h_aw.symm ▸ h_amin) h_empty h_lt) ts
    (by
      intro z hz;simp at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · dsimp [P_qc];rw [projected5Formula];exact qc
      · dsimp [P_ql];rw [projected2Formula];exact ql
      · exact (projectedValue2Read slotProgram ts 2 0 3).mpr qe
      · exact (projectedValue3Read countProgram ts 2 0 3 5).mpr qm
      · exact (projectedValue2Read plus ts 5 2 6).mpr kr
      · dsimp [P_ac];rw [projected5Formula];exact ac
      · exact (projectedValue3Read countProgram ts 2 7 3 8).mpr aw
      · dsimp [P_amin];rw [projected2Formula];exact amin
      · dsimp [P_empty];rw [projected2Formula];exact empty
      · dsimp [P_lt];rw [projected2Formula];exact lt) goal

#print axioms emptyRefinementReject

end OrdinalProperties.Goodstein.Coded
