import LogicCommon.Hilbert

/-! Contextual derivations in the original Hilbert calculus. The
context is a nested implication, not an additional proof rule. -/
set_option autoImplicit false
set_option warningAsError true
namespace LogicCommon.Hilbert.Context
universe u
variable {F : Type u} (H : Hilbert F)

def close : List F→F→F
  | [],p=>p
  | q::Γ,p=>H.imp q (close Γ p)

def D (Γ : List F) (p : F) : Prop := H.derives (close H Γ p)

theorem mapImp (Γ : List F) {p q : F} (h : H.derives (H.imp p q)) :
    H.derives (H.imp (close H Γ p) (close H Γ q)) := by
  induction Γ with
  | nil => exact h
  | cons a Γ ih => exact H.mp (H.k2 a (close H Γ p) (close H Γ q)) (H.mp (H.k1 _ a) ih)

theorem dist (Γ : List F) (p q : F) :
    H.derives (H.imp (close H Γ (H.imp p q)) (H.imp (close H Γ p) (close H Γ q))) := by
  induction Γ with
  | nil => exact H.imp_id _
  | cons a Γ ih => exact H.imp_syl (mapImp H [a] ih) (H.k2 a (close H Γ p) (close H Γ q))

theorem mp {Γ : List F} {p q : F} (h : D H Γ (H.imp p q)) (hp : D H Γ p) : D H Γ q :=
  H.mp (H.mp (dist H Γ p q) h) hp

theorem lift (Γ : List F) {p : F} (h : H.derives p) : D H Γ p := by
  induction Γ with
  | nil => exact h
  | cons a Γ ih => exact H.mp (H.k1 _ a) ih

theorem introConst (Γ : List F) (p : F) : H.derives (H.imp p (close H Γ p)) := by
  induction Γ with
  | nil => exact H.imp_id _
  | cons a Γ ih => exact H.imp_syl ih (H.k1 _ a)

theorem hyp {Γ : List F} {p : F} (h : p∈Γ) : D H Γ p := by
  induction Γ with
  | nil => simp at h
  | cons a Γ ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact introConst H Γ p
    · exact H.mp (H.k1 _ a) (ih h)

theorem applyClose {Γ Δ : List F} {p : F} (d : D H Δ (close H Γ p))
    (h : ∀ a∈Γ, D H Δ a) : D H Δ p := by
  induction Γ with
  | nil => exact d
  | cons a Γ ih =>
    exact ih (mp H d (h a (by simp))) (fun b hb=>h b (by simp [hb]))

theorem weaken {Γ Δ : List F} {p : F} (d : D H Γ p)
    (sub : ∀ a∈Γ, a∈Δ) : D H Δ p :=
  applyClose H (lift H Δ d) (fun a ha=>hyp H (sub a ha))

theorem close_append (Γ Δ : List F) (p : F) : close H (Γ++Δ) p=close H Γ (close H Δ p) := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih => simp [close,ih]

theorem introImp {Γ : List F} {p q : F} (h : D H (Γ++[p]) q) : D H Γ (H.imp p q) := by
  simpa only [D,close_append,close] using h

/-- The same propositional Hilbert interface in any finite context.
All existing generic propositional proof builders can be reused. -/
def under (Γ : List F) : Hilbert F where
  derives := D H Γ
  imp := H.imp
  neg := H.neg
  mp := mp H
  k1 p q := lift H Γ (H.k1 p q)
  k2 p q r := lift H Γ (H.k2 p q r)
  k3 p q := lift H Γ (H.k3 p q)

theorem discharge {Γ Δ : List F} {p : F} (d : D H (Γ++Δ) p) : D H Γ (close H Δ p) := by
  simpa only [D,close_append] using d

theorem andIntro {Γ : List F} {p q : F} (hp : D H Γ p) (hq : D H Γ q) : D H Γ (H.and p q) :=
  (under H Γ).and_intro hp hq

theorem iffIntro {Γ : List F} {p q : F} (hpq : D H Γ (H.imp p q)) (hqp : D H Γ (H.imp q p)) :
    D H Γ (H.iff p q) := andIntro H hpq hqp

/-- A quantifier sort supplying its actual distribution,
vacuity and generalization rules. No substitution or semantics assumed. -/
structure Quantifier (V : Type) (H : Hilbert F) where
  all : V→F→F
  fresh : V→F→Prop
  gen : ∀ x {p}, H.derives p→H.derives (all x p)
  dist : ∀ x p q, H.derives (H.imp (all x (H.imp p q)) (H.imp (all x p) (all x q)))
  vacuous : ∀ x p, fresh x p→H.derives (H.imp p (all x p))

theorem allMove {V : Type} (Q : Quantifier V H) (Γ : List F) (x : V) (p : F)
    (fresh : ∀ a∈Γ,Q.fresh x a) :
    H.derives (H.imp (Q.all x (close H Γ p)) (close H Γ (Q.all x p))) := by
  induction Γ with
  | nil => exact H.imp_id _
  | cons a Γ ih =>
    have d : D H [Q.all x (close H (a::Γ) p),a] (Q.all x (close H Γ p)) :=
      mp H (mp H (lift H _ (Q.dist x a (close H Γ p))) (hyp H (by simp [close])))
        (mp H (lift H _ (Q.vacuous x a (fresh a (by simp)))) (hyp H (by simp [close])))
    exact mp H (lift H _ (ih (fun b hb=>fresh b (by simp [hb])))) d

theorem gen {V : Type} (Q : Quantifier V H) {Γ : List F} {x : V} {p : F} (h : D H Γ p)
    (fresh : ∀ a∈Γ,Q.fresh x a) : D H Γ (Q.all x p) :=
  H.mp (allMove H Q Γ x p fresh) (Q.gen x h)

#print axioms under
#print axioms gen
end LogicCommon.Hilbert.Context
