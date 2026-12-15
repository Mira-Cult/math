import PAStrong
/-!
Finite local chart over an old comparison A. In the standard instance:
B is the highest-disagreement comparison; C(a,z) is the cone fixing
all coordinates above a as in z; R(a,x,d) gives the coefficient of x at a.
The displayed local laws live INSIDE the source formula. They make proof
data independent of the implementation of arithmetic coding.
-/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib

abbrev Axis (x y : Term) : F := .pin .axis x y .zero
abbrev B (w x : Term) : F := .pin .before w x .zero
abbrev C (a z x : Term) : F := .pin .cone a z x
abbrev R (a x d : Term) : F := .pin .coeff a x d
abbrev P (x : Term) : F := .probe x

def Top (x a : Term) : F :=
  .yes (C a x x) (.all 7 (.arr (C a x (V 7)) (.all 8
    (.arr (B (V 8) (V 7)) (C a x (V 8))))))

def Lower (a d w : Term) : F :=
  .some 9 (.yes (.lt (V 9) d) (R a w (V 9)))

def Bottom (x a z d : Term) : F :=
  .all 8 (.arr (B (V 8) x) (.arr (C a z (V 8)) (Lower a d (V 8))))

def Nest (x a z d b v : Term) : F :=
  .yes (C a z v) (.all 8 (.arr (B (V 8) v)
    (.arr (C a z (V 8)) (.either (C b x (V 8)) (Lower a d (V 8))))))

def Child (x a z d b : Term) : F :=
  .yes (Axis b a) (.yes (C b x x)
    (.all 7 (.arr (C b x (V 7)) (Nest x a z d b (V 7)))))

def Branch (x a z d : Term) : F :=
  .either (Bottom x a z d) (.some 6 (Child x a z d (V 6)))

def Policy (x a : Term) : F :=
  .yes (.some 5 (R a x (V 5)))
       (.all 3 (.arr (C a (V 3) x) (.all 5 (.arr (R a x (V 5)) (Branch x a (V 3) (V 5))))))

def Good (x : Term) : F :=
  .yes (.some 2 (Top x (V 2))) (.all 2 (Policy x (V 2)))

def Edge (w x : Term) : F := .yes (Good x) (B w x)
def Step (x : Term) : F := .arr (.all 0 (.arr (Edge (V 0) x) (P (V 0)))) (P x)
def H : F := .all 1 (Step (V 1))
def Demand : F := .arr H (.all 1 (P (V 1)))

/-- Equivalent to the minimum statement by contraposition, but formulated
with no need for choice or the generation of a numerical minimum. -/
def Visitors (a z v : Term) : F :=
  .all 8 (.arr (B (V 8) v) (.arr (C a z (V 8)) (P (V 8))))

def Closed (a z : Term) : F :=
  .all 7 (.arr (C a z (V 7)) (.arr (Visitors a z (V 7)) (P (V 7))))

def AllIn (a z : Term) : F := .all 4 (.arr (C a z (V 4)) (P (V 4)))

def M (a : Term) : F :=
  .all 3 (.arr (Closed a (V 3)) (AllIn a (V 3)))

def Q (a z d : Term) : F :=
  .all 4 (.arr (C a z (V 4)) (.arr (R a (V 4) d) (P (V 4))))

def From (a : Term) : F := .all 21 (.arr (Axis (V 21) a) (M (V 21)))

def AxisTI : F := .arr (.all 20 (.arr (From (V 20)) (M (V 20)))) (.all 20 (M (V 20)))

namespace Rule
variable {G : List F} {p q : F}

def pair (a : Rule G p) (b : Rule G q) : Rule G (.yes p q) :=
  introNo (b.more _) ((at0 G _).use (a.more _))

def noted (G : List F) (i : Nat) (p : F) (h : G[i]? = some p := by rfl) := varGet p i h

def pass {x : Term} (s : Rule G (Step x)) (u : Rule (Good x::G) (P x))
    (fresh : clear 0 (.no (Good x) :: .no (P x) :: G)) : Rule G (P x) := by
  let J := .no (P x)::G
  let K := .no (Good x)::J
  have vac : Rule (Edge (V 0) x::K) (P (V 0)) :=
    (at0 K (Edge (V 0) x)).fst.clash ((at0 J _).more _) _
  have no : Rule K (P x) := ((s.more _).more _).use (bind 0 vac.pack (by decide) fresh)
  have good : Rule J (Good x) := contra no ((at0 G _).more _)
  exact contra ((u.pack.more _).use good) (at0 G _)

end Rule
end PALogic.Spec.PA.Unary.Fib
