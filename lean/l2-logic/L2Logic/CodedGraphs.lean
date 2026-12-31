import L2Logic.CodedOmega

/-! The graph coding relation is itself an ordinary L2 arithmetic
formula using only +, multiplication, equality and number quantifiers.
This is the elementary arithmetic component of graph representation.
-/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega
open PALogic.Spec.PA L2

theorem twiceTri (n : Nat) : 2*Aperture.Batch.tri n=n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Aperture.Batch.tri,Nat.mul_add,Nat.add_mul] at ih ⊢
    omega

def pairFormula (x y z : Term) : L2.Form :=
  .eq (.add z z) (.add (.mul (.add x y) (.succ (.add x y))) (.add y y))

theorem pairFormula_exact (R : Real) (a b : Assignment) (x y z : Term) :
    holds R a b (pairFormula x y z) ↔ pair (x.eval (lookup a)) (y.eval (lookup a))=z.eval (lookup a) := by
  change z.eval (lookup a)+z.eval (lookup a) =
    (x.eval (lookup a)+y.eval (lookup a))*(x.eval (lookup a)+y.eval (lookup a)+1)+
    (y.eval (lookup a)+y.eval (lookup a)) ↔ _
  unfold pair Aperture.Batch.encode
  rw [←twiceTri]
  omega

theorem evalFresh (a : Assignment) (t : Term) (z k : Nat) (h : z∉t.vars) :
    t.eval (lookup ((z,k)::a))=t.eval (lookup a) := by
  induction t with
  | var i =>
    have ne : i≠z := by intro e; apply h; simp [Term.vars,e]
    simp [Term.eval,lookup,ne]
  | zero => rfl
  | succ t ih => simp only [Term.vars] at h; simp [Term.eval,ih h]
  | add t u ih jh => simp only [Term.vars,List.mem_append,not_or] at h; simp [Term.eval,ih h.1,jh h.2]
  | mul t u ih jh => simp only [Term.vars,List.mem_append,not_or] at h; simp [Term.eval,ih h.1,jh h.2]

theorem holdsAnd (R : Real) (a b : Assignment) (p q : L2.Form) :
    holds R a b (.and p q) ↔ (holds R a b p ∧ holds R a b q) := by
  classical
  change ¬ (holds R a b p → ¬ holds R a b q) ↔ _
  by_cases hp : holds R a b p <;> by_cases hq : holds R a b q <;> simp [hp,hq]

theorem holdsEx0 (R : Real) (a b : Assignment) (x : Nat) (p : L2.Form) :
    holds R a b (.ex0 x p) ↔ ∃ k, holds R ((x,k)::a) b p := by
  change (¬ ∀ k, ¬ holds R ((x,k)::a) b p) ↔ _
  exact Classical.not_forall_not

theorem holdsEx1 (R : Real) (a b : Assignment) (X : Nat) (p : L2.Form) :
    holds R a b (.ex1 X p) ↔ ∃ i, holds R a ((X,i)::b) p := by
  change (¬ ∀ i, ¬ holds R a ((X,i)::b) p) ↔ _
  exact Classical.not_forall_not

def graphMember (X z : Nat) (x y : Term) : L2.Form :=
  .ex0 z (.and (pairFormula x y (.var z)) (.mem (.var z) X))

theorem graphMember_arith (X z : Nat) (x y : Term) : IsArith (graphMember X z x y) := by
  simp [graphMember,L2.Form.ex0,L2.Form.and,pairFormula,IsArith]

theorem graphMember_exact (R : Real) (a b : Assignment) (X z : Nat) (x y : Term)
    (hx : z∉x.vars) (hy : z∉y.vars) :
    holds R a b (graphMember X z x y) ↔
      member R (lookup b X) (pair (x.eval (lookup a)) (y.eval (lookup a))) := by
  rw [graphMember,holdsEx0]
  have zval (k : Nat) : (Term.var z).eval (lookup ((z,k)::a))=k := by simp [Term.eval,lookup]
  simp only [holdsAnd,pairFormula_exact,holds,zval]
  change (∃ k, pair (x.eval (lookup ((z,k)::a))) (y.eval (lookup ((z,k)::a))) = k ∧
    member R (lookup b X) k) ↔ _
  simp only [evalFresh a x z _ hx,evalFresh a y z _ hy]
  constructor
  · rintro ⟨k,rfl,h⟩; exact h
  · intro h; exact ⟨_,rfl,h⟩

#print axioms pairFormula_exact
#print axioms graphMember_arith
#print axioms graphMember_exact
end L2Logic.CodedOmega
