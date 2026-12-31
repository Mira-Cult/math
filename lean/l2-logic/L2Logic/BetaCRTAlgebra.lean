import L2Logic.ArithmeticCongruenceMod

/-! Explicit modular inverse between beta moduli and the constructive
one-step CRT algebra. No general Euclidean or CRT axiom is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA
variable {T : L2.Form→Prop} {Γ : List L2.Form}
local infixl:65 " +ₜ " => Term.add
local infixl:70 " *ₜ " => Term.mul

namespace Polynomial
theorem instantiateCongr (f g : Nat→Term) (h : ∀ n,D T Γ (.eq (f n) (g n))) (p : Term) :
    D T Γ (.eq (instantiate f p) (instantiate g p)) := by
  induction p <;> first
  | exact eqRefl _
  | exact h _
  | exact congrSucc ‹_›
  | exact congrAdd ‹_› ‹_›
  | exact congrMul ‹_› ‹_›

theorem instantiateCompose (f : Nat→Term) (g : Nat→Term) (p : Term) :
    instantiate f (instantiate g p)=instantiate (fun n=>instantiate f (g n)) p := by
  induction p <;> simp_all [instantiate]
end Polynomial

def modulus (a C : Term) : Term := .num 1 +ₜ a *ₜ C
def inverseTerm (a b C e : Term) : Term :=
  .num 1 +ₜ (b *ₜ C) *ₜ (a *ₜ e *ₜ b)

/-- For beta moduli with C a multiple of b-a, a concrete natural
inverse and the two signed congruence witnesses. -/
def pairwiseInverse {a b C d e : Term} (diff : D T Γ (.eq b (a +ₜ d)))
    (multiple : D T Γ (.eq C (d *ₜ e))) :
    Congruence T Γ (modulus b C) (modulus a C *ₜ inverseTerm a b C e) (.num 1) := by
  refine ⟨a *ₜ a *ₜ e,(a *ₜ e *ₜ b) *ₜ modulus a C,?_⟩
  let A : Term:=.var 0
  let B : Term:=.var 1
  let K : Term:=.var 2
  let E : Term:=.var 3
  let delta : Term:=.var 4
  let lhs:=modulus A K *ₜ inverseTerm A B K E +ₜ modulus B K *ₜ (A *ₜ A *ₜ E)
  let rhs:=Term.num 1 +ₜ modulus B K *ₜ ((A *ₜ E *ₜ B) *ₜ modulus A K)
  let atom : Nat→Term:=fun |0=>a |1=>b |2=>C |3=>e |_=>d
  let rewriteVar : Nat→Term:=fun |1=>A +ₜ delta |2=>delta *ₜ E |n=>.var n
  let atom' : Nat→Term:=fun n=>Polynomial.instantiate atom (rewriteVar n)
  have h : ∀ n, D T Γ (.eq (atom n) (atom' n)) := by
    intro n
    cases n with
    | zero=>exact eqRefl _
    | succ n=>cases n with
      | zero=>exact diff
      | succ n=>cases n with
        | zero=>exact multiple
        | succ n=>cases n with
          | zero=>exact eqRefl _
          | succ n=>exact eqRefl _
  have middle : D T Γ (.eq (Polynomial.instantiate atom' lhs) (Polynomial.instantiate atom' rhs)) := by
    rw [← Polynomial.instantiateCompose atom rewriteVar lhs,← Polynomial.instantiateCompose atom rewriteVar rhs]
    exact Polynomial.ring _ _ atom (by decide)
  exact eqTrans (eqTrans (Polynomial.instantiateCongr atom atom' h lhs) middle)
    (eqSymm (Polynomial.instantiateCongr atom atom' h rhs))

def promoteSolution (A P inv r m0 : Term) : Term :=
  A +ₜ (P *ₜ inv) *ₜ (r +ₜ m0 *ₜ A)

/-- A current-product inverse allows fitting the next remainder by
adding a multiple of the old product. -/
def promoteCorrect {A P inv r m0 : Term}
    (h : Congruence T Γ (.succ m0) (P *ₜ inv) (.num 1)) :
    Congruence T Γ (.succ m0) (promoteSolution A P inv r m0) r := by
  let delta:=r +ₜ m0 *ₜ A
  have c := Congruence.addLeft A (h.mulRight delta)
  have eq : D T Γ (.eq (A +ₜ Term.num 1 *ₜ delta) (r +ₜ (.succ m0) *ₜ A)) :=
    Polynomial.ring (.var 0 +ₜ .num 1 *ₜ (.var 1 +ₜ .var 2 *ₜ .var 0))
      (.var 1 +ₜ (.succ (.var 2)) *ₜ .var 0) (fun |0=>A |1=>r |_=>m0) (by decide)
  exact c.trans ((Congruence.ofEq eq).trans (Congruence.addMultiple (.succ m0) r A))

def promotePreserves {A P inv r m0 m k : Term} (h : D T Γ (.eq P (m *ₜ k))) :
    Congruence T Γ m (promoteSolution A P inv r m0) A := by
  let delta:=r +ₜ m0 *ₜ A
  have e1 : D T Γ (.eq (promoteSolution A P inv r m0) (A +ₜ (m *ₜ k) *ₜ inv *ₜ delta)) :=
    congrAddRight A (congrMulLeft delta (congrMulLeft inv h))
  have e2 : D T Γ (.eq (A +ₜ (m *ₜ k) *ₜ inv *ₜ delta) (A +ₜ m *ₜ (k *ₜ inv *ₜ delta))) :=
    Polynomial.ring (.var 0 +ₜ (.var 1 *ₜ .var 2) *ₜ .var 3 *ₜ .var 4)
      (.var 0 +ₜ .var 1 *ₜ (.var 2 *ₜ .var 3 *ₜ .var 4))
      (fun |0=>A |1=>m |2=>k |3=>inv |_=>delta) (by decide)
  exact (Congruence.ofEq (eqTrans e1 e2)).trans (Congruence.addMultiple m A (k *ₜ inv *ₜ delta))

def inverseProduct {m P Q x y : Term}
    (p : Congruence T Γ m (P *ₜ x) (.num 1))
    (q : Congruence T Γ m (Q *ₜ y) (.num 1)) :
    Congruence T Γ m ((P *ₜ Q) *ₜ (x *ₜ y)) (.num 1) := by
  have e1 : D T Γ (.eq ((P *ₜ Q) *ₜ (x *ₜ y)) ((P *ₜ x) *ₜ (Q *ₜ y))) :=
    Polynomial.ring ((.var 0 *ₜ .var 1) *ₜ (.var 2 *ₜ .var 3))
      ((.var 0 *ₜ .var 2) *ₜ (.var 1 *ₜ .var 3))
      (fun |0=>P |1=>Q |2=>x |_=>y) (by decide)
  have e2 : D T Γ (.eq (Term.num 1 *ₜ Term.num 1) (.num 1)):=Polynomial.oneMul _
  exact (Congruence.ofEq e1).trans ((p.mul q).trans (Congruence.ofEq e2))

#print axioms pairwiseInverse
#print axioms promoteCorrect
#print axioms promotePreserves
#print axioms inverseProduct
end L2Logic.ACA0.Context
