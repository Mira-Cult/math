import Lean
import C1Interpolation

namespace C1Elementarity
open C1Interpolation
universe u
variable {α : Type u}
variable (op : α → α → α)
local infixl:70 " ⋆ " => op
variable (ld : ∀ a b c : α, op a (op b c) = op (op a b) (op a c))
variable (cancel : ∀ a b c : α, op a b = op a c → b = c)

-- Full first-order language of a magma with equality; bottom, implication,
-- and existential quantification suffice classically.
inductive Expr (n : Nat) where
  | var (i : Fin n)
  | app (a b : Expr n)
def Expr.eval {n : Nat} (env : Fin n → α) : Expr n → α
  | .var i => env i
  | .app a b => op (Expr.eval env a) (Expr.eval env b)
inductive Formula : Nat → Type where
  | eq {n : Nat} (a b : Expr n) : Formula n
  | bot {n : Nat} : Formula n
  | imp {n : Nat} (a b : Formula n) : Formula n
  | ex {n : Nat} (body : Formula (n+1)) : Formula n

def push {n : Nat} (a : α) (env : Fin n → α) : Fin (n+1) → α := Fin.cases a env
def Formula.sat {n : Nat} (env : Fin n → α) : Formula n → Prop
  | .eq a b => Expr.eval op env a = Expr.eval op env b
  | .bot => False
  | .imp a b => Formula.sat env a → Formula.sat env b
  | .ex body => ∃ a : α, Formula.sat (push a env) body

def applyEnv {n : Nat} (a : α) (env : Fin n → α) : Fin n → α :=
  fun i => op a (env i)

theorem push_translation {n : Nat} (a b : α) (env : Fin n → α) :
    applyEnv op a (push b env) = push (a ⋆ b) (applyEnv op a env) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

include ld in
theorem eval_translation {n : Nat} (a : α) (env : Fin n → α) (t : Expr n) :
    Expr.eval op (applyEnv op a env) t = a ⋆ Expr.eval op env t := by
  induction t with
  | var i => rfl
  | app b c ib ic =>
    change (Expr.eval op (applyEnv op a env) b) ⋆
      (Expr.eval op (applyEnv op a env) c) =
      a ⋆ (Expr.eval op env b ⋆ Expr.eval op env c)
    rw [ib,ic]
    exact (ld _ _ _).symm

-- Finite simultaneous range coverage. It includes witness and original
-- parameters, not just the translated parameters.
def FiniteRange : Prop :=
  ∀ (a : α) (n : Nat) (env : Fin n → α), ∃ r : α,
      op r r = a ∧ ∀ i, ∃ c : α, op r c = env i
variable (range : FiniteRange op)

include ld in
theorem collapse_on_range (r z v c : α)
    (hs : op r r = z) (hr : op r c = v) :
    op r v = op z v := by
  rw [← hr, ld, hs]

include ld cancel range in
theorem elementary {n : Nat} (f : Formula n) (z : α) (env : Fin n → α) :
    Formula.sat op (applyEnv op z env) f ↔ Formula.sat op env f := by
  induction f generalizing z with
  | eq a b =>
    simp only [Formula.sat, eval_translation op ld]
    constructor
    · exact cancel z _ _
    · intro h; rw [h]
  | bot => rfl
  | imp a b ia ib =>
    change (Formula.sat op (applyEnv op z env) a → Formula.sat op (applyEnv op z env) b) ↔
      (Formula.sat op env a → Formula.sat op env b)
    rw [ia z env, ib z env]
  | @ex n body ih =>
    change (∃ b : α, Formula.sat op (push b (applyEnv op z env)) body) ↔
      (∃ d : α, Formula.sat op (push d env) body)
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨r,hs,hr⟩ := range z (n+1) (push b env)
      obtain ⟨d,hd⟩ := hr 0
      have hd' : op r d = b := hd
      have henv : applyEnv op r env = applyEnv op z env := by
        funext i
        obtain ⟨c,hc⟩ := hr i.succ
        have hc' : op r c = env i := hc
        exact collapse_on_range op ld r z (env i) c hs hc'
      have h : Formula.sat op (applyEnv op r (push d env)) body := by
        rw [push_translation, hd', henv]
        exact hb
      exact ⟨d,(ih r (push d env)).mp h⟩
    · rintro ⟨d,hd⟩
      refine ⟨op z d, ?_⟩
      rw [← push_translation]
      exact (ih z (push d env)).mpr hd

#print axioms elementary

section Canonical
variable (g : Nat → α)
variable (gs : ∀ i, g i = op (g (i+1)) (g (i+1)))
variable (coverage : ∀ a : α, ∃ k : Nat, ∃ t : Term, Term.eval op (g k) t = a)

include ld gs coverage in
theorem finite_cofinal (n lower : Nat) (env : Fin n → α) :
    ∃ k : Nat, lower ≤ k ∧ ∀ i, ∃ t : Term, Term.eval op (g k) t = env i := by
  induction n generalizing lower with
  | zero =>
    refine ⟨lower,Nat.le_refl _,?_⟩
    intro i
    exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨l,hl,t,ht⟩ := cofinal_of_coverage op ld g gs coverage (env 0) lower
    obtain ⟨k,hk,htail⟩ := ih l (fun i => env i.succ)
    have hshift : uword op (g k) (k-l) = g l := by
      have h := stage_shift op ld g gs l (k-l)
      rw [show l+(k-l)=k by omega] at h
      exact h
    refine ⟨k,by omega,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => htail j) i
    refine ⟨Term.subst (herring (k-l)) t,?_⟩
    rw [eval_subst,eval_herring,hshift,ht]

include ld gs coverage in
theorem finite_range_of_chain : FiniteRange op := by
  intro a n env
  obtain ⟨k,_,h⟩ := finite_cofinal op ld g gs coverage n 0 env
  obtain ⟨r,c,hs,hr⟩ := shared_square_root_of_coverage op ld g gs coverage a (g k)
  refine ⟨r,hs,?_⟩
  intro i
  obtain ⟨t,ht⟩ := h i
  refine ⟨Term.eval op c t,?_⟩
  rw [eval_left_hom op ld, hr, ht]

include ld cancel gs coverage in
theorem elementary_of_chain {n : Nat} (f : Formula n) (z : α) (env : Fin n → α) :
    Formula.sat op (applyEnv op z env) f ↔ Formula.sat op env f :=
  elementary op ld cancel (finite_range_of_chain op ld g gs coverage) f z env

#print axioms finite_cofinal
#print axioms elementary_of_chain
end Canonical
end C1Elementarity

