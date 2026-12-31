import FiniteOrderCollapsing.Lazy.CostGrade
set_option autoImplicit false
namespace FiniteTrace.LazyFlat
open StructuralMajorant OrdinalAnalysis
universe u
noncomputable section

/-- The support-free initial block of natural-number constants,
preceding all admitted typed operators and their endpoint singletons. -/
def fullCostLT {A : RelationalOrder.{u}} {g : Nat} :
    Sum Nat (GradePosition A g)→Sum Nat (GradePosition A g)→Prop
  | .inl a,.inl b=>a<b
  | .inl _,.inr _=>True
  | .inr _,.inl _=>False
  | .inr a,.inr b=>actualGradeLT a b

theorem fullCostWF (A : RelationalOrder.{u}) (hA : WellFounded A.lt) (g : Nat) :
    WellFounded (fullCostLT (A:=A) (g:=g)) := by
  have leftAcc : ∀ n : Nat, Acc (fullCostLT (A:=A) (g:=g)) (.inl n) := by
    intro n
    induction n using Nat.lt_wfRel.wf.induction with
    | h n ih =>
      constructor
      intro p hp
      cases p with
      | inl a=>exact ih a hp
      | inr=>contradiction
  have rightAcc (a : GradePosition A g) (ha : Acc actualGradeLT a) :
      Acc (fullCostLT (A:=A) (g:=g)) (.inr a) := by
    induction ha with
    | intro a _ ih =>
      constructor
      intro p hp
      cases p with
      | inl n=>exact leftAcc n
      | inr b=>exact ih b hp
  constructor
  intro p
  cases p with
  | inl n=>exact leftAcc n
  | inr a=>exact rightAcc a ((actualGradeWF A hA g).apply a)

def cutAllowed {A : RelationalOrder.{u}} {g : Nat} (N : Nat) : Sum Nat (GradePosition A g)→Prop
  | .inl _=>True
  | .inr p=>certWeight p.1.val≤N

/-- Actual finite weighted cutoff F_{g,N}, interpreted over any
well-ordered support alphabet, is well-founded under the same
literal raw comparison as the full grade. -/
theorem fixedCutWF (A : RelationalOrder.{u}) (hA : WellFounded A.lt) (g N : Nat) :
    WellFounded (fun p q : {x : Sum Nat (GradePosition A g) // cutAllowed N x} =>
      fullCostLT p.val q.val) :=
  InvImage.wf Subtype.val (fullCostWF A hA g)

#print axioms fullCostWF
#print axioms fixedCutWF
end
end FiniteTrace.LazyFlat
