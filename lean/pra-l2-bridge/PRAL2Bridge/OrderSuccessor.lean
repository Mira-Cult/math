import PRAL2Bridge.PRAProgramsModelTransfer
import L2Logic.PRWellFoundedness
import ArithmeticCoding.SuccessorOrder
import PRALogic.ModelArithmetic

set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.PRWellFoundedness
open L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open LogicCommon.Hilbert
open L2Logic.Arithmetized
open L2Logic.Arithmetized.Relation

abbrev addTop := Aperture.Code.adjoinTop

namespace Source
open Aperture.PRA

theorem addTopShift {M : Type} [Ops M] [Model M] (p : PR 2) (vs : Fin 2→M) :
    eval (.comp (addTop p) (fun i=>inc (.proj i))) vs=eval p vs := by
  rw [Equations.comp]
  simp only [incE,Equations.proj,Aperture.Code.adjoinTop,chooseE,condS,twoE,oneE,predE,predS]
  unfold at2
  congr 1
  funext i
  refine Fin.cases rfl (fun j=>?_ ) i
  exact Fin.cases rfl (fun k=>Fin.elim0 k) j

theorem addTopZeroFirst {M : Type} [Ops M] [Model M] (p : PR 2) (vs : Fin 1→M) :
    eval (.comp (addTop p) (Fin.cases .zero (fun _=>.proj 0))) vs=Z := by
  rw [Equations.comp]
  simp only [Aperture.Code.adjoinTop,chooseE,Equations.zero,Equations.proj,Fin.cases_zero,condZ]

end Source

variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem graphSuccArg {m : Nat} (ts : Fin m→Term) (i : Fin m) :
    D T Γ (graph (inc (.proj i)) ts (.succ (ts i))) := by
  unfold inc one
  exact graphCompIntro .succ (Fin.cases (.proj i) Fin.elim0) ts
    (Fin.cases (ts i) Fin.elim0) (.succ (ts i))
    (fun j=>Fin.cases (eqRefl _) (fun z=>Fin.elim0 z) j) (eqRefl _)

theorem addTopRelSucc (p : PR 2) (a b : Term) :
    D T Γ (rel (addTop p) (.succ a) (.succ b)) ↔ D T Γ (rel p a b) := by
  let ts:=pairTerms a b
  let gs : Fin 2→PR 2:=fun i=>inc (.proj i)
  have e : (fun i=>.succ (ts i))=pairTerms (.succ a) (.succ b) := by
    funext i
    exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
  have h := graphCompValues (T:=T) (Γ:=Γ) (addTop p) gs ts (fun i=>.succ (ts i)) (.num 1)
    (fun i=>graphSuccArg ts i)
  rw [e] at h
  exact h.symm.trans (graphFromModelEquality _ _ (fun M _ _ v=>Source.addTopShift p v) ts (.num 1))

theorem addTopRelZero (p : PR 2) (a : Term) (d : D T Γ (rel (addTop p) .zero a)) : D T Γ (.eq .zero (.num 1)) := by
  let ts : Fin 1→Term:=Fin.cases a Fin.elim0
  let gs : Fin 2→PR 1:=Fin.cases .zero (fun _=>.proj 0)
  have args (i : Fin 2) : D T Γ (graph (gs i) ts (pairTerms .zero a i)) := by
    refine Fin.cases (eqRefl _) (fun j=>?_ ) i
    exact Fin.cases (eqRefl _) (fun z=>Fin.elim0 z) j
  have h := (graphCompValues (addTop p) gs ts (pairTerms .zero a) (.num 1) args).mpr d
  exact (graphFromModelEquality _ (.zero : PR 1) (fun M _ _ v=> by rw [Source.addTopZeroFirst, Aperture.PRA.Equations.zero]) ts (.num 1)).mp h

#print axioms Source.addTopShift
#print axioms Source.addTopZeroFirst
#print axioms addTopRelSucc
#print axioms addTopRelZero
end L2Logic.ACA0.PRWellFoundedness
