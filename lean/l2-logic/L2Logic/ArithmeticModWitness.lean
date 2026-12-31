import L2Logic.BetaCRTAlgebra
import L2Logic.ArithmeticOrderLemmas

/-! Object existential rules connecting literal modular witness records
with fixed arithmetic invariant formulas. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls
variable {T : L2.Form→Prop} {Γ Δ : List L2.Form}
local infixl:65 " +ₜ " => Term.add
local infixl:70 " *ₜ " => Term.mul

namespace Congruence
def weaken {m a b : Term} (p : Congruence T Γ m a b) (h : ∀ f∈Γ,f∈Δ) :
    Congruence T Δ m a b :=
  ⟨p.left,p.right,Context.weaken p.eq h⟩

def changeMod {m n a b : Term} (p : Congruence T Γ m a b) (e : D T Γ (.eq m n)) :
    Congruence T Γ n a b :=
  ⟨p.left,p.right,eqTrans (eqTrans (eqSymm (congrAddRight a (congrMulLeft p.left e))) p.eq)
    (congrAddRight b (congrMulLeft p.right e))⟩

end Congruence

def congBody (u v : Nat) (m a b : Term) : L2.Form :=
  .eq (a +ₜ m *ₜ .var u) (b +ₜ m *ₜ .var v)

theorem congFormula_free (u v : Nat) (m a b : Term) (x : Nat)
    (h : x∈(congFormula u v m a b).freeNumVars) :
    x≠u ∧ x≠v ∧ (x∈m.vars ∨ x∈a.vars ∨ x∈b.vars) := by
  simp [congFormula,L2.Form.ex0,L2.Form.freeNumVars,Term.vars] at h
  rcases h with h|h|h|h <;> exact ⟨h.2.1,h.2.2,by first | exact .inl h.1 | exact .inr (.inl h.1) | exact .inr (.inr h.1)⟩

/-- Eliminate the two literal existential binders, preserving the
chosen terms and their actual contextual equality proof. -/
theorem congElim {u v : Nat} {m a b : Term} {goal : L2.Form}
    (d : D T Γ (congFormula u v m a b))
    (fu : ∀ f∈Γ,u∉f.freeNumVars) (fv : ∀ f∈Γ,v∉f.freeNumVars)
    (gu : u∉goal.freeNumVars) (gv : v∉goal.freeNumVars)
    (branch : Congruence T ((Γ++[.ex0 v (congBody u v m a b)])++[congBody u v m a b]) m a b →
      D T ((Γ++[.ex0 v (congBody u v m a b)])++[congBody u v m a b]) goal) :
    D T Γ goal := by
  let E : L2.Form := .ex0 v (congBody u v m a b)
  have inner : D T (Γ++[E]) goal := by
    apply ex0Elim (hyp (by simp) : D T (Γ++[E]) E)
    · exact branch ⟨.var u,.var v,hyp (by simp [congBody])⟩
    · intro f hf
      rcases List.mem_append.mp hf with h|h
      · exact fv _ h
      · have e : f=E:=by simpa using h
        subst f; simp [E,L2.Form.ex0,L2.Form.freeNumVars]
    · exact gv
  exact ex0Elim d inner fu gu

def inverseFormula (x u v : Nat) (m P : Term) : L2.Form :=
  .ex0 x (congFormula u v m (P *ₜ .var x) (.num 1))

theorem inverseIntro {x u v : Nat} {m P X : Term} (p : Congruence T Γ m (P *ₜ X) (.num 1))
    (xu : x≠u) (xv : x≠v) (uv : u≠v) (hx : x∉m.vars ∧ x∉P.vars)
    (hu : u∉m.vars ∧ u∉P.vars ∧ u∉X.vars)
    (hv : v∉m.vars ∧ v∉P.vars ∧ v∉X.vars) (hvl : v∉p.left.vars) :
    D T Γ (inverseFormula x u v m P) := by
  have proof : D T Γ (congFormula u v m (P *ₜ X) (.num 1)) :=
    congIntro p uv ⟨hu.1,by simp [Term.vars,hu.2.1,hu.2.2],by simp [Term.num,Term.vars]⟩
      ⟨hv.1,by simp [Term.vars,hv.2.1,hv.2.2],by simp [Term.num,Term.vars]⟩ hvl
  apply ex0Intro (s:=X)
  · simp [congFormula,L2.Form.ex0,SafeSubst0,hu.2.2,hv.2.2]
  · simpa [congFormula,L2.Form.ex0,L2.Form.subst0,Term.subst,term_subst_of_not_mem m x _ hx.1,
      term_subst_of_not_mem P x _ hx.2,Ne.symm xu,Ne.symm xv,Term.num] using proof

#print axioms congElim
#print axioms inverseIntro
end L2Logic.ACA0.Context
