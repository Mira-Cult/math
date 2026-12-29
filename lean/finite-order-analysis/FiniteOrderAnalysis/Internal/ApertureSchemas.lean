import FiniteOrderAnalysis.Internal.ApertureModel
namespace Aperture.Model
open Z3Source

theorem distinct (s : SortTy) : s ≠ .set s := by
  intro h
  have := congrArg SortTy.level h
  simp [SortTy.level] at this

theorem member (ρ : Env) (s : SortTy) (i : Nat) :
    holds ρ (.mem s (Tm.var0 s) (.setVar s i)) ↔
      (show D s → Prop from ρ (.set s) i) (ρ s 0) := by
  rw [holds,varZero,term,dite_eq_left rfl]

theorem comp (ρ : Env) (s : SortTy) (a : Fm) : holds ρ (compFormula s a) := by
  let X : D (.set s) := fun x => holds (bind ρ s x) a
  refine ⟨X,?_⟩
  intro x
  have left : holds (bind (bind ρ (.set s) X) s x) (.mem s (Tm.var0 s) (.setVar s 0)) ↔
      holds (bind ρ s x) a := by
    rw [member,front]
    simp only [bind,other _ (distinct s),self,put]
    rfl
  have right : holds (bind (bind ρ (.set s) X) s x) (a.lift (.set s) 0) ↔
      holds (bind ρ s x) a := by
    have e := commute ρ (.set s) s 0 X x
    simp only [under,Ne.symm (distinct s),ite_false] at e
    change holds (bind (ins ρ (.set s) 0 X) s x) _ ↔ _
    rw [← e,lift]
  exact ⟨fun u => right.mpr (left.mp u),fun u => left.mpr (right.mp u)⟩

theorem extensional (ρ : Env) (s : SortTy) : holds ρ (extFormula s) := by
  intro X Y h
  simp only [holds,term,dite_true,front,Formula.push]
  change X = Y
  apply funext
  intro x
  apply propext
  have el : ∀ i, holds (bind (bind (bind ρ (.set s) X) (.set s) Y) s x)
      (.mem s (Tm.var0 s) (.setVar s i)) ↔
      (show D s → Prop from (bind (bind ρ (.set s) X) (.set s) Y) (.set s) i) x := by
    intro i
    rw [member,front]
    simp only [bind,other _ (distinct s)]
    rfl
  have iff := Iff.intro (h x).1 (h x).2
  rw [el,el,front,front] at iff
  exact iff

theorem succSwap (ρ : Env) (n : Nat) :
    ins (bind ρ .nat n) .nat 0 (n+1 : Nat) =
      ins (bind ρ .nat (n+1 : Nat)) .nat 1 n := by
  funext s
  by_cases h : SortTy.nat = s
  · subst s
    rw [self,self,front,front]
    funext i
    match i with
    | 0 | 1 => rfl
    | i+2 => simp [put,Formula.push]
  · simp only [bind,other _ h]

theorem successor (ρ : Env) (a : Fm) (n : Nat) :
    holds (bind ρ .nat n) a.substSucc ↔ holds (bind ρ .nat (n+1 : Nat)) a := by
  rw [Fm.substSucc,substFm _ .nat 0 _ (.num (.succ (.var 0))) rfl]
  change holds (ins (bind ρ .nat n) .nat 0 (n+1 : Nat)) _ ↔ _
  rw [succSwap,lift]

theorem inductionRule (ρ : Env) (a : Fm) : holds ρ (indFormula a) := by
  intro zero step n
  change Nat at n
  induction n with
  | zero => exact (substFm ρ .nat 0 a (.num .zero) rfl).mp zero
  | succ n ih => exact (successor ρ a n).mp (step n ih)

theorem pa (ρ : Env) (ax : PAAxiom) : holds ρ ax.formula := by
  cases ax with
  | succNeZero => exact fun _ => Nat.succ_ne_zero _
  | succInj => exact fun _ _ h => Nat.succ.inj h
  | addZero => exact fun n => Nat.add_zero n
  | addSucc => exact fun n m => Nat.add_succ n m
  | mulZero => exact fun n => Nat.mul_zero n
  | mulSucc => exact fun n m => Nat.mul_succ n m

#print axioms comp
#print axioms extensional
#print axioms inductionRule
end Aperture.Model
