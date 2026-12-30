import SourceProofTransport.Calculus.GentzenTypedEGenGrowth

namespace Aperture.Tier.GentzenTypedECompositional.Scoped.Fork
open Aperture.Pure.Oracle (E Data Dialogue Job Eval Has)
open Aperture.Pure (extend)
open Native.Ask (Check)
open Growth (T U tyHeight)

def A1 (a : Ty) := Ty.arr a a
def A2 (a : Ty) := A1 (A1 a)

/-- The same old captured polymorphic value is first invoked at A→A,
then at (A→A)→(A→A). The second real adapter captures the actual first
returned value. Both branches really contribute their own calls. -/
def body : E :=
  .bind (.ret 1) (.bind (.lam (.ret 2)) (.bind (.call 1 0)
    (.bind (.ret 4) (.bind (.lam (.ret 2)) (.bind (.call 1 0)
      (.bind (.call 0 3) (.call 0 7)))))))

def grow : E := .lam (.lam body)

def first (a : Ty) : Check 0 [a,U] (.ret 1) (.arr (A1 a) (A1 a)) :=
  Growth.request a

def second (a : Ty) : Check 0 [A1 a,A1 a,.arr (A1 a) (A1 a),a,U]
    (.ret 4) (.arr (A2 a) (A2 a)) :=
  .spec (g:=0) (j:=0) (m:=.ret 4) (a:=.arr T T) (A2 a) (by decide) trivial (.ret rfl)

def typed : Check 0 [] grow (.arr U U) :=
  .lam (.gen trivial (.lam
    (.bind (first T)
      (.bind (a := A1 T) (.lam (.ret rfl))
        (.bind (a := A1 T) (.call (a := A1 T) rfl rfl)
          (.bind (second T)
            (.bind (a := A2 T) (.lam (.ret rfl))
              (.bind (a := A2 T) (.call (a := A2 T) rfl rfl)
                (.bind (a := A1 T) (.call (a := A1 T) rfl rfl)
                  (.call (a := T) rfl rfl))))))))))

def held : Nat → Env → Data
  | 0,ρ => .clos (.ret 0) ρ
  | n+1,ρ => .clos body (extend (held n ρ) ρ)

theorem grows (n : Nat) (ρ : Env) :
    Eval (.invoke (.clos (.lam body) ρ) (held n ρ)) (.leaf (held (n+1) ρ)) := .beta .lam

def pre (ρ : Env) (n : Nat) (x : Data) : Env := extend x (extend (held n ρ) ρ)
def p1 (ρ : Env) (n : Nat) (x : Data) := extend (held n ρ) (pre ρ n x)
def k1 (ρ : Env) (n : Nat) (x : Data) := Data.clos (.ret 2) (p1 ρ n x)
def q1 (ρ : Env) (n : Nat) (x : Data) := extend (k1 ρ n x) (p1 ρ n x)
def p2 (ρ : Env) (n : Nat) (x : Data) := extend (held n ρ) (extend (k1 ρ n x) (q1 ρ n x))
def k2 (ρ : Env) (n : Nat) (x : Data) := Data.clos (.ret 2) (p2 ρ n x)
def q2 (ρ : Env) (n : Nat) (x : Data) := extend (k2 ρ n x) (p2 ρ n x)

theorem same_old_capture (ρ : Env) (n : Nat) (x : Data) :
    pre ρ n x 1 = held n ρ ∧ p2 ρ n x 0 = held n ρ ∧ p2 ρ n x 1 = k1 ρ n x :=
  ⟨rfl,rfl,rfl⟩

inductive Demand (ρ : Env) : Nat → Ty → Data → Type where
  | done (a : Ty) (x : Data) : Demand ρ 0 a x
  | fork {n a x}
      (left : Check 0 [a,U] (.ret 1) (.arr (A1 a) (A1 a)))
      (right : Check 0 [A1 a,A1 a,.arr (A1 a) (A1 a),a,U] (.ret 4) (.arr (A2 a) (A2 a)))
      (use1 : Demand ρ n (A1 a) (k1 ρ n x))
      (use2 : Demand ρ n (A2 a) (k2 ρ n x)) : Demand ρ (n+1) a x

def wanted (ρ : Env) (n : Nat) (a : Ty) (x : Data) : Demand ρ n a x :=
  match n with
  | 0 => .done a x
  | n+1 => .fork (first a) (second a)
    (wanted ρ n _ _) (wanted ρ n _ _)

def budget : Nat → Nat
  | 0 => 2
  | n+1 => 2*budget n+20

private theorem billBindLeaf {ρ : Env} {f b : E} {v out : Data} {n q : Nat}
    (e : Bill (.run f ρ) (.leaf v) n)
    (k : Bill (.run b (extend v ρ)) (.leaf out) q) :
    Bill (.run (.bind f b) ρ) (.leaf out) (n+q+1) := by
  refine Bill.bind (k:=fun _ => .leaf out) e ?_
  intro y pre
  cases pre
  exact k

/-- Exact composition of delivered old applications. The second
captured K is the one that closes over the first actual leaf. -/
theorem assemble {ρ n x}
    (hp : Bill (.invoke (held n ρ) (k1 ρ n x)) (.leaf (k1 ρ n x)) (budget n))
    (hq : Bill (.invoke (held n ρ) (k2 ρ n x)) (.leaf (k2 ρ n x)) (budget n)) :
    Bill (.invoke (held (n+1) ρ) x) (.leaf x) (budget (n+1)) := by
  have m1 : Bill (.run (.ret 1) (pre ρ n x)) (.leaf (held n ρ)) 1 := .ret
  have m2 : Bill (.run (.lam (.ret 2)) (p1 ρ n x)) (.leaf (k1 ρ n x)) 1 := .lam
  have m3 : Bill (.run (.call 1 0) (q1 ρ n x)) (.leaf (k1 ρ n x)) (budget n+1) := .call hp
  have m4 : Bill (.run (.ret 4) (extend (k1 ρ n x) (q1 ρ n x))) (.leaf (held n ρ)) 1 := .ret
  have m5 : Bill (.run (.lam (.ret 2)) (p2 ρ n x)) (.leaf (k2 ρ n x)) 1 := .lam
  have m6 : Bill (.run (.call 1 0) (q2 ρ n x)) (.leaf (k2 ρ n x)) (budget n+1) := .call hq
  have m7 : Bill (.run (.call 0 3) (extend (k2 ρ n x) (q2 ρ n x))) (.leaf (k1 ρ n x)) 3 :=
    .call (.beta .ret)
  have m8 : Bill (.run (.call 0 7) (extend (k1 ρ n x) (extend (k2 ρ n x) (q2 ρ n x))))
      (.leaf x) 3 := .call (.beta .ret)
  have bill := Bill.beta (billBindLeaf m1 (billBindLeaf m2 (billBindLeaf m3
    (billBindLeaf m4 (billBindLeaf m5 (billBindLeaf m6 (billBindLeaf m7 m8)))))))
  have count : 1 + (1 + (budget n + 1 + (1 + (1 + (budget n + 1 + (3 + 3 + 1) + 1) + 1) + 1) + 1) + 1) + 1 + 1 =
      budget (n+1) := by simp [budget]; omega
  exact count ▸ bill


theorem Demand.bills {ρ n a x} (d : Demand ρ n a x) :
    Bill (.invoke (held n ρ) x) (.leaf x) (budget n) := by
  induction d with
  | done => exact .beta .ret
  | fork _ _ _ _ hp hq => exact assemble hp hq

theorem budget_exact (n : Nat) : budget n + 20 = 22*(2^n) := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [budget,Nat.pow_succ]
    omega

def closureHeight : Ty → Nat := tyHeight

theorem both_raise_type (a : Ty) :
    closureHeight (A1 a) = closureHeight a + 1 ∧
    closureHeight (A2 a) = closureHeight a + 2 := by
  simp [closureHeight,A2,A1,tyHeight]

#print axioms Demand.bills
#print axioms budget_exact
#print axioms same_old_capture

end Aperture.Tier.GentzenTypedECompositional.Scoped.Fork
