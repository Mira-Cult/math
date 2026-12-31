import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetBadBoundSource
import PRAL2Bridge.PredicateCaseTransfer
import PRAL2Bridge.PredicateOrderTransfer

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Model
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}
attribute [local instance] Classical.propDecidable

theorem alphabetWeakCompareCases (e f:Term)(goal:L2Logic.L2.Form)
    (weak:D T Γ (graph rawLess (v2 e f) .zero))
    (low:D T (Γ++[graph rawLess (v2 f e) (.num 1)]) goal)
    (eq:D T (Γ++[.eq e f]) goal):D T Γ goal:=by
  let swapped:=projectPR rawLess (v2 (1:Fin 2) 0)
  let ts:=v2 e f
  have h:= (notLessGraph e f).mpr weak
  refine graphFiniteCaseSplit notLessProgram [swapped,eqProgram] ?_ ts h goal ?_
  · intro M _ _ xs h
    have inp:xs=v2 (xs 0) (xs 1):=by
      funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
    have weak:lessM (xs 0) (xs 1)=Z:=(notLessProgramIff _ _).mp (by rw [inp,args2Push] at h;exact h)
    by_cases ef:xs 0=xs 1
    · refine ⟨eqProgram,by simp,?_⟩
      have q:at2 eqProgram (xs 0) (xs 1)=O:=(eqProgramIff _ _).mpr ef
      have inp:xs=v2 (xs 0) (xs 1):=by
        funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
      rw [inp,args2Push];exact q
    · have p:=pairOrderM (xs 0) (xs 1)
      rw [PairOrder,ite_eq_right ef] at p
      rcases p with p|p
      · rw [weak] at p;exact False.elim (Equations.nz _ p.1.symm)
      · refine ⟨swapped,by simp,?_⟩
        unfold swapped projectPR
        rw [Equations.comp]
        have inp:(fun i=>eval (.proj (v2 (1:Fin 2) 0 i)) xs)=v2 (xs 1) (xs 0):=by
          funext i;rw [Equations.proj]
          exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
        rw [inp,args2Push];exact p.2
  · intro v hv
    simp at hv
    rcases hv with rfl|rfl
    · let Δ:=Γ++[graph swapped ts (.num 1)]
      have a:D T Δ (graph swapped ts (.num 1)):=hyp (by simp [Δ])
      have b:=(projectGraphRead rawLess (v2 (1:Fin 2) 0) ts (.num 1)).mp a
      have t:(fun i=>ts (v2 (1:Fin 2) 0 i))=v2 f e:=by
        funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
      rw [t] at b
      exact mp (weaken (introImp low) (fun p hp=>List.mem_append_left _ hp)) b
    · let Δ:=Γ++[graph eqProgram ts (.num 1)]
      have a:D T Δ (graph eqProgram ts (.num 1)):=hyp (by simp [Δ])
      have b:D T Δ (.eq e f):=graphConditionalEqValues eqProgram (.proj 0) (.proj 1)
        (by intro M _ _ xs h
            rw [Equations.proj,Equations.proj]
            have inp:xs=v2 (xs 0) (xs 1):=by
              funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
            rw [inp,args2Push] at h
            exact (eqProgramIff _ _).mp h)
        ts e f a (eqRefl _) (eqRefl _)
      exact mp (weaken (introImp eq) (fun p hp=>List.mem_append_left _ hp)) b

#print axioms alphabetWeakCompareCases
end OrdinalProperties.Goodstein.Coded
