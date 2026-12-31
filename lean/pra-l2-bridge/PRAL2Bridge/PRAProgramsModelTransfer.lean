import PRAL2Bridge.PRAL2GraphBridge
import PRALogic.Completeness

/-! Uniform bridge from arbitrary-model PR arithmetic theorems (not
standard-natural-number equalities) to the original L2 graph judgments.
Completeness produces a literal PRA proof before the established
proof-preserving interpretation is applied. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
open Aperture.PRA.Object (Tm Fm)
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def programTm {k : Nat} (f : PR k) : Tm := .op f (fun i=>.var i.val)

def programEquality {k : Nat} (f g : PR k) : Fm := .eq (programTm f) (programTm g)
def predicateFormula {k : Nat} (f : PR k) : Fm := .eq (programTm f) Tm.zero.succ

def envTerms {k : Nat} (ts : Fin k→Term) (i : Nat) : Term := if h:i<k then ts ⟨i,h⟩ else .zero

theorem programTmGraph {k : Nat} (f : PR k) (ts : Fin k→Term) (out : Term)
    (d : D T Γ (graph f ts out)) : D T Γ (termGraph (programTm f) (envTerms ts) out) :=
  termOpIntro f (fun i=>.var i.val) (envTerms ts) ts out
    (fun i=>(termVar i.val (envTerms ts) (ts i) Γ).mpr (by
      have e : envTerms ts i.val=ts i:=by simp [envTerms,i.isLt]
      rw [e]; exact eqRefl _)) d

theorem programTmRead {k : Nat} (f : PR k) (ts : Fin k→Term) (out : Term)
    (d : D T Γ (termGraph (programTm f) (envTerms ts) out)) : D T Γ (graph f ts out) := by
  apply withTermOp f (fun i=>.var i.val) (envTerms ts) out d _ []
  intro Δ zs ext ds res
  have eqs (i : Fin k) : D T Δ (.eq (zs i) (ts i)) := by
    have h:=(termVar i.val (envTerms ts) (zs i) Δ).mp (ds i)
    have e : envTerms ts i.val=ts i:=by simp [envTerms,i.isLt]
    rw [e] at h
    exact eqSymm h
  exact graphEqArgs f zs ts out eqs res

theorem programEqRead {k : Nat} (f g : PR k) (ts : Fin k→Term) (out : Term)
    (d : D T Γ (translate (envTerms ts) (programEquality f g))) :
    D T Γ (graph f ts out) ↔ D T Γ (graph g ts out) := by
  apply Iff.intro
  · intro x
    apply withEqValue (programTm f) (programTm g) (envTerms ts) d _
    intro Δ y ext fv gv
    have ff:=programTmRead f ts (.var y) fv
    have gg:=programTmRead g ts (.var y) gv
    have e:=compileFunctional f Δ ts (.var y) out ff (weaken x ext)
    exact graphEqOutput g ts e gg
  · intro x
    apply withEqValue (programTm f) (programTm g) (envTerms ts) d _
    intro Δ y ext fv gv
    have ff:=programTmRead f ts (.var y) fv
    have gg:=programTmRead g ts (.var y) gv
    have e:=compileFunctional g Δ ts (.var y) out gg (weaken x ext)
    exact graphEqOutput f ts e ff

theorem predicateRead {k : Nat} (f : PR k) (ts : Fin k→Term) :
    D T Γ (translate (envTerms ts) (predicateFormula f)) ↔ D T Γ (graph f ts (.num 1)) := by
  apply translateOpEqValues f (fun i=>.var i.val) Tm.zero.succ (envTerms ts) ts (.num 1)
  · intro i
    apply (termVar i.val (envTerms ts) (ts i) Γ).mpr
    have e : envTerms ts i.val=ts i:=by simp [envTerms,i.isLt]
    rw [e]; exact eqRefl _
  · exact termSuccGraph (envTerms ts) Tm.zero .zero (termZeroGraph _)

namespace Source
open Aperture.PRA Aperture.PRA.Object

theorem programEqualityProof {k : Nat} (f g : PR k)
    (h : ∀ (M : Type) [Ops M] [Model M],∀ xs : Fin k→M, eval f xs=eval g xs) :
    Aperture.PRA.Object.Derives plain [] (programEquality f g) := by
  apply Aperture.PRA.Object.complete
  intro M _ _ _ ν _
  exact h M (fun i=>ν i.val)

theorem predicateImpProof {k : Nat} (f g : PR k)
    (h : ∀ (M : Type) [Ops M] [Model M],∀ xs : Fin k→M, eval f xs=O→eval g xs=O) :
    Aperture.PRA.Object.Derives plain [] (.imp (predicateFormula f) (predicateFormula g)) := by
  apply Aperture.PRA.Object.complete
  intro M _ _ _ ν _ d
  have e : eval f (fun i=>ν i.val)=O:=by simpa [predicateFormula,Fm.holds,programTm,Tm.val,Tm.valSucc,Tm.valZero,O] using d
  have q := h M (fun i=>ν i.val) e
  simpa [predicateFormula,Fm.holds,programTm,Tm.val,Tm.valSucc,Tm.valZero,O] using q
theorem predicateImp2Proof {k : Nat} (f g h : PR k)
    (law : ∀ (M : Type) [Ops M] [Model M],∀ xs : Fin k→M, eval f xs=O→eval g xs=O→eval h xs=O) :
    Aperture.PRA.Object.Derives plain [] (.imp (predicateFormula f) (.imp (predicateFormula g) (predicateFormula h))) := by
  apply Aperture.PRA.Object.complete
  intro M _ _ _ ν _ d e
  have a : eval f (fun i=>ν i.val)=O:=by simpa [predicateFormula,Fm.holds,programTm,Tm.val,Tm.valSucc,Tm.valZero,O] using d
  have b : eval g (fun i=>ν i.val)=O:=by simpa [predicateFormula,Fm.holds,programTm,Tm.val,Tm.valSucc,Tm.valZero,O] using e
  have q := law M (fun i=>ν i.val) a b
  simpa [predicateFormula,Fm.holds,programTm,Tm.val,Tm.valSucc,Tm.valZero,O] using q
end Source

theorem graphFromModelEquality {k : Nat} (f g : PR k)
    (h : ∀ (M : Type) [Aperture.PRA.Ops M] [Aperture.PRA.Model M],∀ xs : Fin k→M,
      Aperture.PRA.eval f xs=Aperture.PRA.eval g xs)
    (ts : Fin k→Term) (out : Term) : D T Γ (graph f ts out) ↔ D T Γ (graph g ts out) := by
  have p : D T [] (translate (envTerms ts) (programEquality f g)) :=
    praLiteralTransfer (Source.programEqualityProof f g h) (envTerms ts)
  exact programEqRead f g ts out (weaken p (by simp))

theorem graphFromModelPredicateImp {k : Nat} (f g : PR k)
    (h : ∀ (M : Type) [Aperture.PRA.Ops M] [Aperture.PRA.Model M],∀ xs : Fin k→M,
      Aperture.PRA.eval f xs=Aperture.PRA.O→Aperture.PRA.eval g xs=Aperture.PRA.O)
    (ts : Fin k→Term) (d : D T Γ (graph f ts (.num 1))) : D T Γ (graph g ts (.num 1)) := by
  have p : D T [] (.imp (translate (envTerms ts) (predicateFormula f)) (translate (envTerms ts) (predicateFormula g))) :=
    praLiteralTransfer (Source.predicateImpProof f g h) (envTerms ts)
  exact (predicateRead g ts).mp (mp (weaken p (by simp)) ((predicateRead f ts).mpr d))

theorem graphFromModelPredicateImp2 {k : Nat} (f g h : PR k)
    (law : ∀ (M : Type) [Aperture.PRA.Ops M] [Aperture.PRA.Model M],∀ xs : Fin k→M,
      Aperture.PRA.eval f xs=Aperture.PRA.O→Aperture.PRA.eval g xs=Aperture.PRA.O→Aperture.PRA.eval h xs=Aperture.PRA.O)
    (ts : Fin k→Term) (d : D T Γ (graph f ts (.num 1))) (e : D T Γ (graph g ts (.num 1))) : D T Γ (graph h ts (.num 1)) := by
  have p : D T [] (.imp (translate (envTerms ts) (predicateFormula f))
      (.imp (translate (envTerms ts) (predicateFormula g)) (translate (envTerms ts) (predicateFormula h)))) :=
    praLiteralTransfer (Source.predicateImp2Proof f g h law) (envTerms ts)
  exact (predicateRead h ts).mp (mp (mp (weaken p (by simp)) ((predicateRead f ts).mpr d)) ((predicateRead g ts).mpr e))

#print axioms graphFromModelPredicateImp2
#print axioms graphFromModelEquality
#print axioms graphFromModelPredicateImp
end L2Logic.ACA0.Context
