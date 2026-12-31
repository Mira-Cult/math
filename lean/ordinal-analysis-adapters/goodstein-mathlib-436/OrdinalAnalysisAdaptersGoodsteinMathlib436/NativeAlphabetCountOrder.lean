import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetRosterTools
import PRAL2BridgeMathlib436.LiteralComparisonReadback
import PRAL2Bridge.PredicateCaseTransfer

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open OrdinalProperties.Goodstein.Model
open L2Logic.CodedOmega.Literal.L2Transfer
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem ltProgramRead (a b:Term):
    D T Γ (graph ltProgram (v2 a b) (.num 1))↔D T Γ (.lt a b):=
  ltFlagRead (.proj 0) (.proj 1) (v2 a b) a b (eqRefl _) (eqRefl _)

theorem countOrderCases (m n:Term)(goal:L2Logic.L2.Form)
    (lower:D T (Γ++[graph ltProgram (v2 n m) (.num 1)]) goal)
    (le:D T (Γ++[graph leProgram (v2 m n) (.num 1)]) goal):D T Γ goal:=by
  let ts:=v2 m n
  let R:=projectPR ltProgram (v2 (1:Fin 2) 0)
  have one:D T Γ (graph (constant 1) ts (.num 1)):=
    graphCompIntro .succ (fun _=>.zero) ts (fun _=>.zero) _ (fun _=>eqRefl _) (eqRefl _)
  refine graphFiniteCaseSplit (constant 1) [R, leProgram] ?_ ts one goal ?_
  · intro M _ _ xs _
    have inp:xs=v2 (xs 0) (xs 1):=by
      funext i;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun t=>Fin.elim0 t) k) i
    rcases leOrLt (xs 0) (xs 1) with le|lt
    · refine ⟨leProgram,by simp,?_⟩
      have q:at2 leProgram (xs 0) (xs 1)=O:=(leProgramIff _ _).mpr le
      rw [inp,args2Push];exact q
    · refine ⟨R,by simp,?_⟩
      unfold R projectPR
      rw [Equations.comp]
      have q:(fun i=>eval (.proj (v2 (1:Fin 2) 0 i)) xs)=v2 (xs 1) (xs 0):=by
        funext i;rw [Equations.proj]
        exact Fin.cases rfl (fun k=>Fin.cases rfl (fun t=>Fin.elim0 t) k) i
      rw [q,args2Push]
      exact (ltProgramIff _ _).mpr lt
  · intro r hr
    simp at hr
    rcases hr with rfl|rfl
    · let Δ:=Γ++[graph R ts (.num 1)]
      have a:D T Δ (graph R ts (.num 1)):=hyp (by simp [Δ])
      have b:=(projectGraphRead ltProgram (v2 (1:Fin 2) 0) ts (.num 1)).mp a
      rw [mapArgs2] at b
      exact mp (weaken (introImp lower) (fun f h=>List.mem_append_left _ h)) b
    · exact le

#print axioms ltProgramRead
#print axioms countOrderCases
end OrdinalProperties.Goodstein.Coded
