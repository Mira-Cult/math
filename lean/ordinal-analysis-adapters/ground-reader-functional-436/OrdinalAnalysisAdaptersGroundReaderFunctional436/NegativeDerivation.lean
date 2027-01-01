import L2Logic.ACA0Context
/-! Constructive logical proof data for the negative presentation of
the original L2 language. Atomic membership is a decidable numerical
test under the type-one interpretation; the only stability leaves are
atomic. No general double-negation-elimination constructor exists.
The parameter Leaf is an explicit independent nonlogical proof family.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Ground.Negative
open L2Logic L2Logic.L2
open L2Logic.ACA0.Context (safeNumSelf safeSetSelf substNumSelf substSetSelf)
open PALogic.Spec.PA (Term)

inductive Atomic : Form→Prop where
  | eq (t u : Term) : Atomic (.eq t u)
  | lt (t u : Term) : Atomic (.lt t u)
  | mem (t : Term) (X : Nat) : Atomic (.mem t X)

inductive ND (Leaf : Form→Type) : List Form→Form→Type where
  | hypothesis {Γ p} : p∈Γ → ND Leaf Γ p
  | leaf {Γ p} : Leaf p → ND Leaf Γ p
  | weakening {Γ Δ p} : (∀ q,q∈Γ→q∈Δ) → ND Leaf Γ p → ND Leaf Δ p
  | impI {Γ p q} : ND Leaf (p::Γ) q → ND Leaf Γ (.imp p q)
  | impE {Γ p q} : ND Leaf Γ (.imp p q) → ND Leaf Γ p → ND Leaf Γ q
  | negI {Γ p} : ND Leaf (p::Γ) .bot → ND Leaf Γ (.neg p)
  | negE {Γ p} : ND Leaf Γ (.neg p) → ND Leaf Γ p → ND Leaf Γ .bot
  | abort {Γ p} : ND Leaf Γ .bot → ND Leaf Γ p
  | atomStable {Γ p} : Atomic p → ND Leaf Γ (.imp (.neg (.neg p)) p)
  | all0I {Γ x p} : (∀ q,q∈Γ→x∉q.freeNumVars) → ND Leaf Γ p → ND Leaf Γ (.all0 x p)
  | all0E {Γ x p} (t : Term) : SafeSubst0 x t p → ND Leaf Γ (.all0 x p) → ND Leaf Γ (p.subst0 x t)
  | all1I {Γ X p} : (∀ q,q∈Γ→X∉q.freeSetVars) → ND Leaf Γ p → ND Leaf Γ (.all1 X p)
  | all1E {Γ X p} (Y : Nat) : SafeSubst1 X Y p → ND Leaf Γ (.all1 X p) → ND Leaf Γ (p.subst1 X Y)
  | eqRefl {Γ} (t : Term) : ND Leaf Γ (.eq t t)
  | eqSubst {Γ p x t u} : SafeSubst0 x t p → SafeSubst0 x u p →
      ND Leaf Γ (.eq t u) → ND Leaf Γ (p.subst0 x t) → ND Leaf Γ (p.subst0 x u)

variable {Leaf : Form→Type}
def ND.closed {Γ p} (d : ND Leaf [] p) : ND Leaf Γ p :=
  .weakening (fun _ h=>False.elim (List.not_mem_nil h)) d
def ND.push {Γ p q} (d : ND Leaf Γ p) : ND Leaf (q::Γ) p :=
  .weakening (fun _ h=>List.mem_cons_of_mem _ h) d

def ND.all0Self {Γ x p} (d : ND Leaf Γ (.all0 x p)) : ND Leaf Γ p := by
  have v:=ND.all0E (.var x) (safeNumSelf x p) d
  exact (substNumSelf x p) ▸ v

def ND.all1Self {Γ X p} (d : ND Leaf Γ (.all1 X p)) : ND Leaf Γ p := by
  have v:=ND.all1E X (safeSetSelf X p) d
  exact (substSetSelf X p) ▸ v

/-- Negative formulas with decidable atoms are stable constructively.
The universal cases generalize only after their sole outer hypothesis
has bound the relevant variable. This is executable proof data. -/
def stable (p : Form) : ND Leaf [] (.imp (.neg (.neg p)) p) :=
  match p with
  | .eq t u=>.atomStable (.eq t u)
  | .lt t u=>.atomStable (.lt t u)
  | .mem t X=>.atomStable (.mem t X)
  | .neg p=>by
    apply ND.impI
    apply ND.negI
    apply ND.negE (p:=.neg (.neg p)) (ND.hypothesis (by simp))
    apply ND.negI
    exact ND.negE (p:=p) (ND.hypothesis (by simp)) (ND.hypothesis (by simp))
  | .imp p q=>by
    apply ND.impI
    apply ND.impI
    apply ND.impE (stable q).closed
    apply ND.negI
    apply ND.negE (p:=.neg (.imp p q)) (ND.hypothesis (by simp))
    apply ND.negI
    apply ND.negE (p:=q) (ND.hypothesis (by simp))
    exact ND.impE (p:=p) (ND.hypothesis (by simp)) (ND.hypothesis (by simp))
  | .all0 x p=>by
    apply ND.impI
    apply ND.all0I (x:=x)
    · intro q h
      simp only [List.mem_singleton] at h
      subst q
      simp [Form.freeNumVars]
    · apply ND.impE (stable p).closed
      apply ND.negI
      apply ND.negE (p:=.neg (.all0 x p)) (ND.hypothesis (by simp))
      apply ND.negI
      exact ND.negE (p:=p) (ND.hypothesis (by simp)) (ND.all0Self (x:=x) (ND.hypothesis (by simp)))
  | .all1 X p=>by
    apply ND.impI
    apply ND.all1I (X:=X)
    · intro q h
      simp only [List.mem_singleton] at h
      subst q
      simp [Form.freeSetVars]
    · apply ND.impE (stable p).closed
      apply ND.negI
      apply ND.negE (p:=.neg (.all1 X p)) (ND.hypothesis (by simp))
      apply ND.negI
      exact ND.negE (p:=p) (ND.hypothesis (by simp)) (ND.all1Self (X:=X) (ND.hypothesis (by simp)))

#print axioms stable
end Ground.Negative
