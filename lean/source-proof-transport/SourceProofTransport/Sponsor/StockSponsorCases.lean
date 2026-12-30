import SourceProofTransport.Sponsor.StockSponsorStaticRec
/-!
**Search terms** · finite clause dispatch | primitive recursive case expression |
branch-indexed environments | constructor inversion
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static

open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (E unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open StockIndexedUnifiedPRScaffold (vec nodeCode walk walkAfterFirst walkFixed iteratePR runIteratePR)

variable {X Y Z : Type} {u v w t : X → Nat} {a b c d i j n : Nat}

variable {r : X → Nat → Nat → Prop}


structure Branch where
  entry : E
  turn : E
  bound : Nat

def Clause.box (c : Clause u r v) : Branch := ⟨c.entry,c.turn,c.bound⟩

def Branch.Holds (b : Branch) (u : Nat) (R : Nat → Nat → Prop) (v : Nat) :=
  Local b.turn R (encode (unary b.entry u) 0) v b.bound

theorem Clause.holds (c : Clause u r v) (x : X) : c.box.Holds (u x) (r x) (v x) := c.ok x

def Branch.either (which : E) (l r : Branch) : Branch :=
  let z : E := .proj 0
  let tag := left (left z)
  let state := pair (right (left z)) (right z)
  let arm := fun p i => wrapResult (one p state) (pair (constant 0)) (pair (constant i))
  ⟨chooseZero which (pair (constant 0) l.entry) (pair (constant 1) r.entry),
    chooseZero tag (arm l.turn 0) (arm r.turn 1),max l.bound r.bound⟩

variable {R : Nat → Nat → Prop} {flag : E} {l q : Branch}

theorem Branch.left_step (e : Local l.turn R (encode i j) a n) :
    Local (either flag l q).turn R (encode (encode 0 i) j) a n := by
  generalize h : encode i j = v at e
  induction e generalizing i j with
  | ret eq => subst_vars; exact .ret (by simp only [either,wrapResult,clock_code,one_run,eq,done])
  | @sub s x k a y n eq u _ ih =>
    subst s
    refine .sub (x:=x) (k:=encode 0 k) ?_ u (ih rfl)
    simp only [either,wrapResult,clock_code,one_run,eq,call]

theorem Branch.right_step (e : Local q.turn R (encode i j) a n) :
    Local (either flag l q).turn R (encode (encode 1 i) j) a n := by
  generalize h : encode i j = v at e
  induction e generalizing i j with
  | ret eq => subst_vars; exact .ret (by simp only [either,wrapResult,clock_code,one_run,eq,done])
  | @sub s x k a y n eq u _ ih =>
    subst s
    refine .sub (x:=x) (k:=encode 1 k) ?_ u (ih rfl)
    simp only [either,wrapResult,clock_code,one_run,eq,call]

theorem Branch.first (h : unary flag a = 0) (e : l.Holds a R b) :
    (either flag l q).Holds a R b := by
  unfold Holds
  simp only [either,clock_code,h]
  exact (left_step (flag:=flag) (q:=q) e).weaken (fun _ _ h => h) (Nat.le_max_left _ _)

theorem Branch.second (h : unary flag a ≠ 0) (e : q.Holds a R b) :
    (either flag l q).Holds a R b := by
  unfold Holds
  simp only [either,clock_code,h]
  exact (right_step (flag:=flag) (l:=l) e).weaken (fun _ _ h => h) (Nat.le_max_right _ _)

def dispatch (flag : E) : List Branch → Branch
  | [] => ⟨constant 0,constant (done 0),0⟩
  | x::xs => .either flag x (dispatch (one pred flag) xs)

theorem dispatch_hit {xs : List Branch} (h : unary flag a = i)
    (e : xs[i]? = some l) (t : l.Holds a R b) : (dispatch flag xs).Holds a R b := by
  induction xs generalizing flag i with
  | nil => simp at e
  | cons x xs ih =>
    rw [dispatch]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at e
      subst x
      exact Branch.first h t
    | succ i =>
      exact Branch.second (by omega) (ih (i:=i) (by rw [Aperture.Code.predEq,h,Nat.add_sub_cancel]) e)

def select (flag : E) (bs : List Branch)
    (proof : ∀ x, (dispatch flag bs).Holds (u x) (r x) (v x)) : Clause u r v :=
  ⟨_,_,_,proof⟩

#print axioms dispatch_hit

end StockSponsor.Static
