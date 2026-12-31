import L2Logic.ArithmeticPolynomial

/-! Congruence arithmetic on literal terms. Each witness carries two
natural multiplier terms and an actual contextual equality derivation.
Object existential introduction/elimination connects the witness API
to the exact arithmetic congruence formula. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls
variable {T : L2.Form→Prop} {Γ : List L2.Form}
local infixl:65 " +ₜ " => Term.add
local infixl:70 " *ₜ " => Term.mul

/-- A signed congruence witness without negative arithmetic terms. -/
structure Congruence (T : L2.Form→Prop) (Γ : List L2.Form) (m a b : Term) where
  left : Term
  right : Term
  eq : D T Γ (.eq (a +ₜ m *ₜ left) (b +ₜ m *ₜ right))

namespace Congruence

def refl (m a : Term) : Congruence T Γ m a a := ⟨.zero,.zero,eqRefl _⟩
def symm {m a b : Term} (w : Congruence T Γ m a b) : Congruence T Γ m b a :=
  ⟨w.right,w.left,eqSymm w.eq⟩

def trans {m a b c : Term} (p : Congruence T Γ m a b) (q : Congruence T Γ m b c) :
    Congruence T Γ m a c := by
  refine ⟨p.left +ₜ q.left,q.right +ₜ p.right,?_⟩
  let u:=p.left
  let v:=p.right
  let w:=q.left
  let z:=q.right
  have a1 : D T Γ (.eq (a +ₜ m *ₜ (u +ₜ w)) ((a +ₜ m *ₜ u) +ₜ m *ₜ w)) :=
    Polynomial.ring (.var 0 +ₜ .var 1 *ₜ (.var 2 +ₜ .var 3))
      ((.var 0 +ₜ .var 1 *ₜ .var 2) +ₜ .var 1 *ₜ .var 3)
      (fun |0=>a |1=>m |2=>u |_=>w) (by decide)
  have a2 := congrAddLeft (m *ₜ w) p.eq
  have a3 : D T Γ (.eq ((b +ₜ m *ₜ v) +ₜ m *ₜ w) ((b +ₜ m *ₜ w) +ₜ m *ₜ v)) :=
    Polynomial.ring ((.var 0 +ₜ .var 1 *ₜ .var 2) +ₜ .var 1 *ₜ .var 3)
      ((.var 0 +ₜ .var 1 *ₜ .var 3) +ₜ .var 1 *ₜ .var 2)
      (fun |0=>b |1=>m |2=>v |_=>w) (by decide)
  have a4 := congrAddLeft (m *ₜ v) q.eq
  have a5 : D T Γ (.eq ((c +ₜ m *ₜ z) +ₜ m *ₜ v) (c +ₜ m *ₜ (z +ₜ v))) :=
    Polynomial.ring ((.var 0 +ₜ .var 1 *ₜ .var 2) +ₜ .var 1 *ₜ .var 3)
      (.var 0 +ₜ .var 1 *ₜ (.var 2 +ₜ .var 3))
      (fun |0=>c |1=>m |2=>z |_=>v) (by decide)
  exact eqTrans (eqTrans (eqTrans (eqTrans a1 a2) a3) a4) a5

def ofEq {m a b : Term} (h : D T Γ (.eq a b)) : Congruence T Γ m a b :=
  ⟨.zero,.zero,congrAddLeft (m *ₜ .zero) h⟩

def addRight {m a b : Term} (p : Congruence T Γ m a b) (c : Term) :
    Congruence T Γ m (a +ₜ c) (b +ₜ c) := by
  refine ⟨p.left,p.right,?_⟩
  have l : D T Γ (.eq ((a +ₜ c) +ₜ m *ₜ p.left) ((a +ₜ m *ₜ p.left) +ₜ c)) :=
    Polynomial.ring ((.var 0 +ₜ .var 1) +ₜ .var 2 *ₜ .var 3)
      ((.var 0 +ₜ .var 2 *ₜ .var 3) +ₜ .var 1)
      (fun |0=>a |1=>c |2=>m |_=>p.left) (by decide)
  have r : D T Γ (.eq ((b +ₜ m *ₜ p.right) +ₜ c) ((b +ₜ c) +ₜ m *ₜ p.right)) :=
    Polynomial.ring ((.var 0 +ₜ .var 2 *ₜ .var 3) +ₜ .var 1)
      ((.var 0 +ₜ .var 1) +ₜ .var 2 *ₜ .var 3)
      (fun |0=>b |1=>c |2=>m |_=>p.right) (by decide)
  exact eqTrans (eqTrans l (congrAddLeft c p.eq)) r

def addLeft {m a b : Term} (c : Term) (p : Congruence T Γ m a b) :
    Congruence T Γ m (c +ₜ a) (c +ₜ b) :=
  (ofEq (lift (addComm c a))).trans ((p.addRight c).trans (ofEq (lift (addComm b c))))

def add {m a b c d : Term} (p : Congruence T Γ m a b) (q : Congruence T Γ m c d) :
    Congruence T Γ m (a +ₜ c) (b +ₜ d) :=
  (p.addRight c).trans (q.addLeft b)

def mulRight {m a b : Term} (p : Congruence T Γ m a b) (c : Term) :
    Congruence T Γ m (a *ₜ c) (b *ₜ c) := by
  refine ⟨p.left *ₜ c,p.right *ₜ c,?_⟩
  have l : D T Γ (.eq ((a *ₜ c) +ₜ m *ₜ (p.left *ₜ c)) ((a +ₜ m *ₜ p.left) *ₜ c)) :=
    Polynomial.ring ((.var 0 *ₜ .var 1) +ₜ .var 2 *ₜ (.var 3 *ₜ .var 1))
      ((.var 0 +ₜ .var 2 *ₜ .var 3) *ₜ .var 1)
      (fun |0=>a |1=>c |2=>m |_=>p.left) (by decide)
  have r : D T Γ (.eq ((b +ₜ m *ₜ p.right) *ₜ c) ((b *ₜ c) +ₜ m *ₜ (p.right *ₜ c))) :=
    Polynomial.ring ((.var 0 +ₜ .var 2 *ₜ .var 3) *ₜ .var 1)
      ((.var 0 *ₜ .var 1) +ₜ .var 2 *ₜ (.var 3 *ₜ .var 1))
      (fun |0=>b |1=>c |2=>m |_=>p.right) (by decide)
  exact eqTrans (eqTrans l (congrMulLeft c p.eq)) r

def mulLeft {m a b : Term} (c : Term) (p : Congruence T Γ m a b) :
    Congruence T Γ m (c *ₜ a) (c *ₜ b) :=
  (ofEq (lift (mulComm c a))).trans ((p.mulRight c).trans (ofEq (lift (mulComm b c))))

def mul {m a b c d : Term} (p : Congruence T Γ m a b) (q : Congruence T Γ m c d) :
    Congruence T Γ m (a *ₜ c) (b *ₜ d) :=
  (p.mulRight c).trans (q.mulLeft b)

def addMultiple (m a k : Term) : Congruence T Γ m (a +ₜ m *ₜ k) a :=
  ⟨.zero,k,Polynomial.ring ((.var 0 +ₜ .var 1 *ₜ .var 2) +ₜ .var 1 *ₜ .zero)
    (.var 0 +ₜ .var 1 *ₜ .var 2) (fun |0=>a |1=>m |_=>k) (by decide)⟩

theorem sameSmall {m a b : Term} (p : Congruence T Γ (.succ m) a b)
    (ha : D T Γ (.lt a (.succ m))) (hb : D T Γ (.lt b (.succ m))) : D T Γ (.eq a b) := by
  let H:=under T Γ
  let c := a +ₜ (.succ m) *ₜ p.left
  have e1 : D T Γ (.eq c (p.left *ₜ (.succ m) +ₜ a)) :=
    Polynomial.ring (.var 0 +ₜ .var 1 *ₜ .var 2) (.var 2 *ₜ .var 1 +ₜ .var 0)
      (fun |0=>a |1=>.succ m |_=>p.left) (by decide)
  have e2 : D T Γ (.eq c (p.right *ₜ (.succ m) +ₜ b)) :=
    eqTrans p.eq (Polynomial.ring (.var 0 +ₜ .var 1 *ₜ .var 2) (.var 2 *ₜ .var 1 +ₜ .var 0)
      (fun |0=>b |1=>.succ m |_=>p.right) (by decide))
  exact H.mp (H.and_right _ _) (divisionUnique (H.and_intro e1 ha) (H.and_intro e2 hb))

end Congruence

def congFormula (u v : Nat) (m a b : Term) : L2.Form :=
  .ex0 u (.ex0 v (.eq (a +ₜ m *ₜ .var u) (b +ₜ m *ₜ .var v)))

theorem congIntro {m a b : Term} (p : Congruence T Γ m a b) {u v : Nat} (uv : u≠v)
    (hu : u∉m.vars ∧ u∉a.vars ∧ u∉b.vars)
    (hv : v∉m.vars ∧ v∉a.vars ∧ v∉b.vars) (hvl : v∉p.left.vars) :
    D T Γ (congFormula u v m a b) := by
  let E := L2.Form.eq (a +ₜ m *ₜ p.left) (b +ₜ m *ₜ .var v)
  have hs : E.subst0 v p.right=.eq (a +ₜ m *ₜ p.left) (b +ₜ m *ₜ p.right) := by
    simp [E,L2.Form.subst0,Term.subst,term_subst_of_not_mem m v _ hv.1,
      term_subst_of_not_mem a v _ hv.2.1,term_subst_of_not_mem b v _ hv.2.2,
      term_subst_of_not_mem p.left v _ hvl]
  have e : D T Γ (.ex0 v E):=ex0Intro trivial (by rw [hs]; exact p.eq)
  apply ex0Intro (s:=p.left)
  · simp [L2.Form.ex0,SafeSubst0,hvl]
  · simpa [E,L2.Form.ex0,L2.Form.subst0,Term.subst,term_subst_of_not_mem m u _ hu.1,
      term_subst_of_not_mem a u _ hu.2.1,term_subst_of_not_mem b u _ hu.2.2,Ne.symm uv] using e

#print axioms Congruence.trans
#print axioms Congruence.mul
#print axioms Congruence.sameSmall
#print axioms congIntro
end L2Logic.ACA0.Context
