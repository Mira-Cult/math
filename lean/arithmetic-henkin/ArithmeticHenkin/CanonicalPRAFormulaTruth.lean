import ArithmeticHenkin.CanonicalNumberQuotient
import PRAL2Bridge.PRATranslatedInduction
import PRALogic.Semantics

/-! Literal original PRA terms and quantifier-free formulas interpreted
in the canonical numerical quotient. The proof translates every
primitive-recursive application through the existing PA graph
compiler; no Boolean equality test or induction circularity enters. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.ArithmeticHenkin
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation
open L2Logic.ACA0.Context LogicCommon.Hilbert Aperture.Bridge
open Aperture.PRA.Object (Tm Fm leSup extend)
open Aperture.PRA (Ops Equations eval)
noncomputable section

section
variable {M : Type} [Ops M] [Equations M]

theorem termProgramValue (t : Tm) (k : Nat) (hk : t.bound≤k) (ν : Nat→M) :
    eval (termProgram k t) (fun i=>ν i.val)=t.val ν := by
  induction t generalizing k with
  | var i=>
    have h : i<k := hk
    simp [termProgram,h,Tm.val,Equations.proj]
  | op f v ih=>
    rw [termProgram,Equations.comp,Tm.val]
    congr 1
    funext i
    exact ih i k (Nat.le_trans (leSup (fun j=>(v j).bound) i) hk)
end

variable {T : L2.Form→Prop} (Dg : LogicalDiagram T)

local instance : Ops (Number Dg) := numberOps Dg
local instance : Equations (Number Dg) := numberEquations Dg

theorem termGraphTruth (t : Tm) (ρ : Nat→Term) (a : Term) :
    Dg.Has (termGraph t ρ a) ↔ t.val (fun i=>mkNumber Dg (ρ i))=mkNumber Dg a := by
  have h := (evalGraphHas Dg (termProgram t.bound t) (fun i=>ρ i.val) a).symm
  rw [termProgramValue t t.bound (Nat.le_refl _) (fun i=>mkNumber Dg (ρ i))] at h
  exact h

theorem hasImp {p q : L2.Form} : Dg.Has (.imp p q) ↔ (Dg.Has p→Dg.Has q) := by
  classical
  refine ⟨Dg.mp,?_⟩
  intro h
  by_cases hp : Dg.Has p
  · exact Dg.mp (Dg.proof ((under T []).k1 q p)) (h hp)
  · exact Dg.mp (Dg.proof ((under T []).ex_falso p q)) ((Dg.neg p).mpr hp)

theorem noBottom : ¬Dg.Has L2.Form.bot := by
  have h : D T [] (.neg L2.Form.bot) := mp ((under T []).dni L2.Form.top) (eqRefl _)
  exact (Dg.neg _).mp (Dg.proof h)

theorem translateTruth (f : Fm) (ρ : Nat→Term) :
    Dg.Has (translate ρ f) ↔ f.holds (fun i=>mkNumber Dg (ρ i)) := by
  induction f with
  | bot=>exact ⟨noBottom Dg,False.elim⟩
  | imp p q ih jh=>simp [translate,Fm.holds,hasImp Dg,ih,jh]
  | eq t u=>
    let a:=representative Dg (t.val (fun i=>mkNumber Dg (ρ i)))
    let b:=representative Dg (u.val (fun i=>mkNumber Dg (ρ i)))
    have ha : Dg.Has (termGraph t ρ a) := (termGraphTruth Dg t ρ a).mpr (representativeExact Dg _).symm
    have hb : Dg.Has (termGraph u ρ b) := (termGraphTruth Dg u ρ b).mpr (representativeExact Dg _).symm
    constructor
    · intro h
      have e : Dg.Has (.eq a b) := Dg.apply
        (Γ:=[translate ρ (.eq t u),termGraph t ρ a,termGraph u ρ b])
        (eqElim t u ρ a b (hyp (by simp)) (hyp (by simp)) (hyp (by simp)))
        (by intro p hp;simp at hp;rcases hp with rfl|rfl|rfl <;> assumption)
      exact (representativeExact Dg _).symm.trans (((numberEqual Dg a b).mpr e).trans (representativeExact Dg _))
    · intro e
      have h : Dg.Has (.eq a b) := (numberEqual Dg a b).mp
        ((representativeExact Dg _).trans (e.trans (representativeExact Dg _).symm))
      exact Dg.apply (Γ:=[termGraph t ρ a,termGraph u ρ b,.eq a b])
        (eqIntro t u ρ a b (hyp (by simp)) (hyp (by simp)) (hyp (by simp)))
        (by intro p hp;simp at hp;rcases hp with rfl|rfl|rfl <;> assumption)

#print axioms termProgramValue
#print axioms translateTruth
end
end L2Logic.ACA0.ArithmeticHenkin
