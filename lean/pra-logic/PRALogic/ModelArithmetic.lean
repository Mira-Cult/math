import PRALogic.Model
import ArithmeticCoding.Numeric
namespace Aperture.PRA
open Bridge Code
variable {M : Type} [Ops M] [Model M] {k : Nat}

attribute [pra_eval] Equations.zero Equations.proj

@[pra_eval] theorem oneE (f : PR 1) (x : PR k) (v : Fin k → M) :
    eval (one f x) v = at1 f (eval x v) := by
  unfold one at1
  rw [Equations.comp]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

@[pra_eval] theorem twoE (f : PR 2) (x y : PR k) (v : Fin k → M) :
    eval (two f x y) v = at2 f (eval x v) (eval y v) := by
  unfold two at2
  rw [Equations.comp]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun l => Fin.elim0 l) j) i

@[pra_eval] theorem incE (x : PR k) (v : Fin k → M) :
    eval (inc x) v = S (eval x v) := oneE _ _ _

def lit : Nat → M
  | 0 => Z
  | n+1 => S (lit n)
@[pra_eval] theorem constE (n : Nat) (v : Fin k → M) :
    eval (constant n) v = lit n := by
  induction n <;> simp_all only [lit,constant,pra_eval]

abbrev switch : PR 3 := .recN (.proj 0) (.proj 3)
def cond (a b c : M) := at3 switch a b c
@[pra_eval] theorem chooseE (x y z : PR k) (v : Fin k → M) :
    eval (chooseZero x y z) v = cond (eval x v) (eval y v) (eval z v) := by
  unfold chooseZero cond at3
  rw [Equations.comp]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun l =>
      Fin.cases rfl (fun m => Fin.elim0 m) l) j) i

@[pra_eval] theorem condZ (b c : M) : cond Z b c = b := by
  unfold cond at3 switch
  rw [Equations.recZ,Equations.proj]; rfl

@[pra_eval] theorem condS (a b c : M) : cond (S a) b c = c := by
  unfold cond at3 switch
  rw [Equations.recS,Equations.proj]; rfl

def P (x : M) := at1 pred x
@[pra_eval] theorem predZ : P (Z:M) = Z := by
  unfold P at1 pred
  rw [Equations.recZ,Equations.zero]

@[pra_eval] theorem predS (x : M) : P (S x) = x := by
  unfold P at1 pred
  rw [Equations.recS,Equations.proj]; rfl

omit [Model M] in
@[pra_eval] theorem predE (x : M) : at1 pred x = P x := rfl

theorem pos {x : M} (h : x ≠ Z) : S (P x) = x := by
  refine Model.induction (fun t : M => t ≠ Z → S (P t) = t) (by pra_matrix) ?_ ?_ x h
  · intro h; exact False.elim (h rfl)
  · intro i _ _
    rw [predS]

theorem casesZS (x : M) : x = Z ∨ ∃ y, x = S y := by
  by_cases h : x = Z
  · exact .inl h
  · exact .inr ⟨_, (pos h).symm⟩

theorem condNZ {x : M} (h : x ≠ Z) (b c : M) : cond x b c = c := by
  rw [← pos h,condS]

def plusM (x y : M) := at2 plus y x
def subM (x y : M) := at2 minus y x
infixl:65 " ⊕ₚ " => plusM
infixl:65 " ⊖ₚ " => subM

@[pra_eval] theorem addE (x y : PR k) (v : Fin k → M) :
    eval (add x y) v = eval x v ⊕ₚ eval y v := twoE _ _ _ _
@[pra_eval] theorem subE (x y : PR k) (v : Fin k → M) :
    eval (sub x y) v = eval x v ⊖ₚ eval y v := twoE _ _ _ _

@[pra_eval] theorem addZ (x : M) : x ⊕ₚ Z = x := by
  unfold plusM at2 plus
  rw [Equations.recZ, Equations.proj]; rfl
@[pra_eval] theorem addS (x y : M) : x ⊕ₚ S y = S (x ⊕ₚ y) := by
  unfold plusM at2 plus
  rw [Equations.recS,incE,Equations.proj]; rfl
@[pra_eval] theorem subZ (x : M) : x ⊖ₚ Z = x := by
  unfold subM at2 minus
  rw [Equations.recZ, Equations.proj]; rfl
@[pra_eval] theorem subS (x y : M) : x ⊖ₚ S y = P (x ⊖ₚ y) := by
  unfold subM at2 minus
  rw [Equations.recS,oneE,Equations.proj]; rfl

theorem addZero (x : M) : Z ⊕ₚ x = x := by
  refine Model.induction (fun t : M => Z ⊕ₚ t = t) (by pra_matrix) (addZ _) ?_ x
  intro i ih
  rw [addS,ih]

theorem addSucc (x y : M) : S x ⊕ₚ y = S (x ⊕ₚ y) := by
  refine Model.induction (fun t => S x ⊕ₚ t = S (x ⊕ₚ t)) (by pra_matrix) ?_ ?_ y
  · rw [addZ,addZ]
  · intro i ih
    rw [addS,ih,addS]

theorem addComm (x y : M) : x ⊕ₚ y = y ⊕ₚ x := by
  refine Model.induction (fun t => x ⊕ₚ t = t ⊕ₚ x) (by pra_matrix) ?_ ?_ y
  · rw [addZ,addZero]
  · intro i ih
    rw [addS,ih,addSucc]

theorem addAssoc (x y z : M) : x ⊕ₚ y ⊕ₚ z = x ⊕ₚ (y ⊕ₚ z) := by
  refine Model.induction (fun t => x ⊕ₚ y ⊕ₚ t = x ⊕ₚ (y ⊕ₚ t)) (by pra_matrix) ?_ ?_ z
  · rw [addZ,addZ]
  · intro i ih
    rw [addS,ih,addS,addS]

end Aperture.PRA
