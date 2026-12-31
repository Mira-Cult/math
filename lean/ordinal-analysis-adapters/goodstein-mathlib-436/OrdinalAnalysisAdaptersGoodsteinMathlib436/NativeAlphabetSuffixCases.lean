import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetRosterTools
import PRAL2Bridge.PredicateCaseTransfer

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Model
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}
attribute [local instance] Classical.propDecidable

theorem suffixCases (k a:Term)(goal:L2Logic.L2.Form)
    (live:D T (Γ++[graph liveProgram (v2 k a) (.num 1)]) goal)
    (zero:D T (Γ++[graph liveFalseProgram (v2 k a) (.num 1)]) goal):D T Γ goal:=by
  let ts:=v2 k a
  have one:D T Γ (graph (constant 1) ts (.num 1)):=
    graphCompIntro .succ (fun _=>.zero) ts (fun _=>.zero) _ (fun _=>eqRefl _) (eqRefl _)
  refine graphFiniteCaseSplit (constant 1) [liveProgram,liveFalseProgram] ?_ ts one goal ?_
  · intro M _ _ xs _
    have inp:xs=v2 (xs 0) (xs 1):=by
      funext i;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun t=>Fin.elim0 t) k) i
    by_cases z:drop (xs 0) (xs 1)=Z
    · refine ⟨liveFalseProgram,by simp,?_⟩
      have q:at2 liveFalseProgram (xs 0) (xs 1)=O:=(liveFalseIff _ _).mpr z
      rw [inp,args2Push];exact q
    · refine ⟨liveProgram,by simp,?_⟩
      have q:at2 liveProgram (xs 0) (xs 1)=O:=(liveProgramIff _ _).mpr z
      rw [inp,args2Push];exact q
  · intro f hf
    simp at hf;rcases hf with rfl|rfl
    · exact live
    · exact zero

#print axioms suffixCases
end OrdinalProperties.Goodstein.Coded
