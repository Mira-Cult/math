import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressFormula
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open Ordinal

noncomputable section
variable {r p : Nat}

theorem Allowed.rankZeroArith {a : Formula} (h : Allowed r p a) (hr : a.rank=0) : a.arithmeticLiteral := by
  cases h <;> simp_all [E,Ebody,witness,cone,edge,P,Formula.rank,Formula.arithmeticLiteral]

theorem Allowed.noRow {i : Nat} {t : NTerm} {b : Bool} : ¬Allowed r p (.row i t b) := by intro h; cases h

theorem Allowed.conjShape {a b : Formula} (h : Allowed r p (.conj a b)) : ∃ x,a=P p (.num x) false ∧ b=cone r p x := by
  cases h
  case point x => exact ⟨x,rfl,rfl⟩

theorem Allowed.disjShape {a b : Formula} (h : Allowed r p (.disj a b)) : ∃ x z,a=.arith r [.num z,.num x] false ∧ b=P p (.num z) true := by
  cases h
  case pair x z => exact ⟨x,z,rfl,rfl⟩

theorem Allowed.allShape {a : Formula} (h : Allowed r p (.all a)) : ∃ x,a=edge r p x (.var 0) := by
  cases h
  case pred x => exact ⟨x,rfl⟩

theorem Allowed.exShape {a : Formula} (h : Allowed r p (.ex a)) : a=Ebody r p := by cases h; rfl

theorem closedNum {t : NTerm} (h : t.free=[]) : ∃ n,t=.num n := by cases t <;> simp_all [NTerm.free]

theorem cutLiteralOfDegreeZero {B : Bank} {C : Formula} (h : (OrdinaryRule.cut C).logical B)
    (hd : (OrdinaryRule.cut C).complex=false) : C.arithmeticLiteral := by
  rcases h.1 with hc|hc
  · cases C <;> simp_all [Formula.complexCut,OrdinaryRule.complex]
    case row i t b => cases b <;> simp_all [Formula.complexCut,OrdinaryRule.complex]
  · exact hc

theorem minorAllowed {B : Bank} {Γ : Sequent} (rule : OrdinaryRule) (h : AllowedSequent r p Γ)
    (hp : rule.principal.Sub Γ) (hl : rule.logical B) (hz : rule.complex=false) (n : Nat) :
    AllowedSequent r p (Γ++rule.minor B n) := by
  intro f hf
  rcases List.mem_append.mp hf with hf|hf
  · exact h _ hf
  · cases rule with
    | conj a b =>
      obtain ⟨x,ha,hb⟩:=Allowed.conjShape (h (.conj a b) (hp _ (by simp [OrdinaryRule.principal])))
      subst a; subst b
      simp only [OrdinaryRule.minor] at hf
      split at hf
      · exact List.mem_singleton.mp hf ▸ Allowed.lit p _ false
      · exact List.mem_singleton.mp hf ▸ Allowed.pred x
    | disj a b right =>
      obtain ⟨x,z,ha,hb⟩:=Allowed.disjShape (h (.disj a b) (hp _ (by simp [OrdinaryRule.principal])))
      subst a; subst b
      simp only [OrdinaryRule.minor] at hf
      split at hf
      · exact List.mem_singleton.mp hf ▸ Allowed.lit p _ true
      · exact List.mem_singleton.mp hf ▸ Allowed.lit r _ false
    | all a =>
      obtain ⟨x,ha⟩:=Allowed.allShape (h (.all a) (hp _ (by simp [OrdinaryRule.principal])))
      subst a
      simp only [OrdinaryRule.minor,List.mem_singleton,coneAt] at hf
      exact hf ▸ Allowed.pair x n
    | ex a t =>
      have ha:=Allowed.exShape (h (.ex a) (hp _ (by simp [OrdinaryRule.principal])))
      subst a
      obtain ⟨x,ht⟩:=closedNum hl.2
      subst t
      simp only [OrdinaryRule.minor,List.mem_singleton,EbodyAt] at hf
      exact hf ▸ Allowed.point x
    | closure i t => exact False.elim (Allowed.noRow (h (.row i t true) (hp _ (by simp [OrdinaryRule.principal]))))
    | cut C =>
      have hc:=cutLiteralOfDegreeZero hl hz
      cases C with
      | arith s xs b =>
        simp only [OrdinaryRule.minor] at hf
        split at hf
        · exact List.mem_singleton.mp hf ▸ Allowed.lit s xs b
        · exact List.mem_singleton.mp hf ▸ Allowed.lit s xs (!b)
      | _ => cases hc

#print axioms minorAllowed
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
