import L2Logic.RCA0Syntax

/-! Binary strings are numbered by the positive binary-heap codes:
empty string 1, and the two children of n are 2n and 2n+1.
A binary branch is a downward-closed unbounded subset of the tree
with no pair of sibling nodes. This gives a literal L2 sentence using
only the existing elementary arithmetic language. -/
set_option autoImplicit false
namespace L2Logic.WKL0
open L2Logic.L2
open PALogic.Spec.PA (Term Env)

def left (t : Term) : Term := .add t t
def right (t : Term) : Term := .succ (left t)

def tree (X : Nat) : Form :=
  .and (.neg (.mem .zero X))
    (.all0 0 (.imp (.lt .zero (.var 0))
      (.imp (.or (.mem (left (.var 0)) X) (.mem (right (.var 0)) X)) (.mem (.var 0) X))))

def unbounded (X : Nat) : Form :=
  .all0 0 (.ex0 1 (.and (.lt (.var 0) (.var 1)) (.mem (.var 1) X)))

def subset (X Y : Nat) : Form :=
  .all0 0 (.imp (.mem (.var 0) X) (.mem (.var 0) Y))

def noFork (X : Nat) : Form :=
  .all0 0 (.neg (.and (.mem (left (.var 0)) X) (.mem (right (.var 0)) X)))

def branch (X Y : Nat) : Form :=
  .and (tree X) (.and (unbounded X) (.and (subset X Y) (noFork X)))

def sentence : Form :=
  .all1 0 (.imp (.and (tree 0) (unbounded 0)) (.ex1 1 (branch 1 0)))

def IsTree (A : Nat → Prop) : Prop :=
  ¬ A 0 ∧ ∀ n, 0<n → (A (n+n) ∨ A (n+n+1)) → A n

def IsUnbounded (A : Nat → Prop) : Prop :=
  ∀ m, ∃ n, m<n ∧ A n

def IsBranch (A T : Nat → Prop) : Prop :=
  IsTree A ∧ IsUnbounded A ∧ (∀ n, A n → T n) ∧
    (∀ n, ¬ (A (n+n) ∧ A (n+n+1)))

def HasWKL (R : CodedOmega.Real) : Prop :=
  ∀ i, IsTree (CodedOmega.member R i) → IsUnbounded (CodedOmega.member R i) →
    ∃ j, IsBranch (CodedOmega.member R j) (CodedOmega.member R i)

private theorem treeExact (R : CodedOmega.Real) (a : Env) (b : IndexEnv Nat) (X : Nat) :
    (tree X).holdsIndexed (CodedOmega.member R) a b ↔ IsTree (CodedOmega.member R (b X)) := by
  simp [tree,IsTree,Indexed.l2_and_holds,Indexed.l2_or_holds,Form.holdsIndexed,left,right,
    PALogic.Spec.PA.Term.eval,PALogic.Spec.PA.Env.update]

private theorem unboundedExact (R : CodedOmega.Real) (a : Env) (b : IndexEnv Nat) (X : Nat) :
    (unbounded X).holdsIndexed (CodedOmega.member R) a b ↔ IsUnbounded (CodedOmega.member R (b X)) := by
  simp [unbounded,IsUnbounded,Form.ex0,Form.holdsIndexed,Indexed.l2_and_holds,
    PALogic.Spec.PA.Term.eval,PALogic.Spec.PA.Env.update,Classical.not_forall,Classical.not_not]

private theorem subsetExact (R : CodedOmega.Real) (a : Env) (b : IndexEnv Nat) (X Y : Nat) :
    (subset X Y).holdsIndexed (CodedOmega.member R) a b ↔
      ∀ n, CodedOmega.member R (b X) n → CodedOmega.member R (b Y) n := by
  simp [subset,Form.holdsIndexed,PALogic.Spec.PA.Term.eval,PALogic.Spec.PA.Env.update]

private theorem noForkExact (R : CodedOmega.Real) (a : Env) (b : IndexEnv Nat) (X : Nat) :
    (noFork X).holdsIndexed (CodedOmega.member R) a b ↔
      ∀ n, ¬ (CodedOmega.member R (b X) (n+n) ∧ CodedOmega.member R (b X) (n+n+1)) := by
  simp [noFork,Form.holdsIndexed,Indexed.l2_and_holds,left,right,
    PALogic.Spec.PA.Term.eval,PALogic.Spec.PA.Env.update]

theorem branchExact (R : CodedOmega.Real) (a : Env) (b : IndexEnv Nat) (X Y : Nat) :
    (branch X Y).holdsIndexed (CodedOmega.member R) a b ↔
      IsBranch (CodedOmega.member R (b X)) (CodedOmega.member R (b Y)) := by
  simp [branch,IsBranch,Indexed.l2_and_holds,treeExact,unboundedExact,subsetExact,noForkExact]

theorem sentenceExact (R : CodedOmega.Real) (a : Env) (b : IndexEnv Nat) :
    sentence.holdsIndexed (CodedOmega.member R) a b ↔ HasWKL R := by
  simp [sentence,HasWKL,Form.holdsIndexed,Indexed.l2_and_holds,Indexed.l2_ex1_holds,
    branchExact,treeExact,unboundedExact,IndexEnv.update,and_imp]

#print axioms branchExact
#print axioms sentenceExact
end L2Logic.WKL0
