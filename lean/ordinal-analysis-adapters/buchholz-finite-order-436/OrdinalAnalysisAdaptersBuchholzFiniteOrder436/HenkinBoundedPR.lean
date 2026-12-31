import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinPRAModel
import FiniteOrderAnalysis.HenkinOrderClosure
import PRALogic.ModelAutomation.PackedCourse
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinBoundedPR
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
noncomputable section
variable {B : Base} {n : Nat}

def allStep (p : PR (n+1)) : PR (n+2) :=
  let yes := Aperture.Code.inc (.zero : PR (n+2))
  Aperture.Code.chooseZero (.proj 0) .zero
    (Aperture.Code.eqIf (.comp p (fun i=>.proj i.succ)) yes yes .zero)

def allBeforePR (p : PR (n+1)) : PR (n+1) := .recN (Aperture.Code.inc .zero) (allStep p)

def val (p : PR (n+1)) (i : Q B) (args : Fin n→Q B) := Numerics.eval B p (Aperture.PRA.push i args)
def allValue (p : PR (n+1)) (i : Q B) (args : Fin n→Q B) := val (allBeforePR p) i args

theorem visibleValue {Y : Type} {e : Y→Assign.Map} {i : Y→Q B} (p : PR (n+1))
    (args : Fin n→Q B) (h : Rich e) (t : Term e i) : Term e (fun y=>val p (i y) args) := by
  apply Term.application p
  intro j
  exact Fin.cases t (fun k=>Term.fixed h (args k)) j

theorem allZero (p : PR (n+1)) (args : Fin n→Q B) : allValue p 0 args=S 0 := by
  unfold allValue val allBeforePR
  change Aperture.PRA.eval (.recN (Aperture.Code.inc .zero) (allStep p))
    (Aperture.PRA.push (0 : Q B) args)=_
  rw [←zeroExact B,Aperture.PRA.Equations.recZ,Aperture.PRA.incE,Aperture.PRA.Equations.zero,succExact,zeroExact]

theorem allSucc (p : PR (n+1)) (i : Q B) (args : Fin n→Q B) :
    allValue p (S i) args=
      if allValue p i args=0 then (0 : Q B) else if val p i args=S 0 then S 0 else 0 := by
  unfold allValue val allBeforePR
  change Aperture.PRA.eval (.recN (Aperture.Code.inc .zero) (allStep p))
    (Aperture.PRA.push (S i) args)=_
  rw [←succExact B i,Aperture.PRA.Equations.recS]
  unfold allStep
  rw [Aperture.PRA.chooseE,Aperture.PRA.Equations.proj]
  change Aperture.PRA.cond (allValue p i args) _ _ =
    if allValue p i args=0 then (0:Q B) else if val p i args=S 0 then S 0 else 0
  by_cases h:allValue p i args=0
  · rw [h,←zeroExact B,Aperture.PRA.condZ,Aperture.PRA.Equations.zero,zeroExact,ite_eq_left rfl]
  · rw [Aperture.PRA.condNZ (fun e=>h (e.trans (zeroExact B))),ite_eq_right h]
    simp only [Aperture.PRA.Packed.eqIfE',Aperture.PRA.incE,Aperture.PRA.Equations.zero,
      Aperture.PRA.Equations.comp,succExact,zeroExact]
    have argEq : (fun i_1=>Aperture.PRA.eval (.proj i_1.succ)
        (Aperture.PRA.push (allValue p i args) (Aperture.PRA.push i args)))=Aperture.PRA.push i args := by
      funext j
      rw [Aperture.PRA.Equations.proj]
      rfl
    erw [argEq]
    rfl

theorem allExact (p : PR (n+1)) (args : Fin n→Q B) :
    ∀ i, (allValue p i args=0∨allValue p i args=S 0) ∧
      (allValue p i args=S 0 ↔ ∀ j,j<i→val p j args=S 0) := by
  apply inductionQ (P:=fun i=>(allValue p i args=0∨allValue p i args=S 0)∧
    (allValue p i args=S 0 ↔∀ j,j<i→val p j args=S 0))
  · let h:=root.next .nat
    let i:=Term.here B base
    let cv:=visibleValue (allBeforePR p) args h i
    let z:=same cv (Term.fixed h 0)
    let o:=same cv (Term.fixed h (S 0))
    apply Form.conj (Form.disj z o)
    have q : Predicate B (fun i=>∀ j,j<i→val p j args=S 0) := by
      apply allQ
      let h':=h.next .nat
      let j:=Term.here B (ext .nat base)
      exact Form.arr (seenLt j i.old) (same (visibleValue p args h' j) (Term.fixed h' (S 0)))
    exact (Form.conj (Form.arr o q) (Form.arr q o)).iffOf fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩
  · rw [allZero]
    exact ⟨.inr rfl,⟨fun _ j h=>(no_lt_zero j h).elim,fun _=>rfl⟩⟩
  · intro i ih
    rw [allSucc]
    have range : ((if allValue p i args=0 then (0 : Q B) else if val p i args=S 0 then S 0 else 0)=0∨
        (if allValue p i args=0 then (0 : Q B) else if val p i args=S 0 then S 0 else 0)=S 0) := by
      by_cases h:allValue p i args=0 <;> by_cases g:val p i args=S 0 <;> simp [h,g]
    refine ⟨range,?_⟩
    have e : (if allValue p i args=0 then (0 : Q B) else if val p i args=S 0 then S 0 else 0)=S 0 ↔
        allValue p i args=S 0∧val p i args=S 0 := by
      rcases ih.1 with h|h <;> by_cases g:val p i args=S 0 <;> simp [h,g,Ne.symm (S_ne_zero (0:Q B)),S_ne_zero]
    rw [e,ih.2]
    constructor
    · intro ⟨hn,hp⟩ j hj
      rcases Numerics.trichotomy j i with lt|eq|gt
      · exact hn j lt
      · exact eq.symm ▸ hp
      · exact (Numerics.not_lt (le_of_lt_s hj) gt).elim
    · intro h
      exact ⟨fun j hj=>h j (Numerics.lt_trans hj (Numerics.le_refl _)),h i (Numerics.le_refl _)⟩

#print axioms allExact
end
end FiniteOrderAnalysis.HenkinBoundedPR

