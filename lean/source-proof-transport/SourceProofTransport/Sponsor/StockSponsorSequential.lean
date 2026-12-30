import SourceProofTransport.Sponsor.StockSponsorClause
/-!
**Search terms** · sequential composition of primitive recursive clauses |
reply-dependent subcall | constant call overhead | continuation stack

While the first part runs, preserve the incoming word. Pass it together
with the actual returned value to the second part. The additive bound
only counts recursive calls made by this clause.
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


variable {p q : E} {R : Nat → Nat → Prop}

def wrapResult (w : E) (finish : E → E) (save : E → E) :=
  chooseZero (left w) (finish (right w)) (pair (left w) (save (right w)))

def join (p mid q : E) : E :=
  let z : E := .proj 0
  let s := left z
  let y := right z
  let a := right s
  let second := fun v => wrapResult (one q v) (pair (constant 0)) (pair (constant 1))
  let first := one p (pair (right a) y)
  chooseZero (left s)
    (wrapResult first
      (fun value => second (pair (one mid (pair (left a) value)) (constant 0)))
      (fun k => pair (constant 0) (pair (left a) k)))
    (second (pair a y))

theorem right_join (e : Local q R (encode i j) b n) (p mid : E) :
    Local (join p mid q) R (encode (encode 1 i) j) b n := by
  generalize h : encode i j = v at e
  induction e generalizing i j with
  | ret eq => subst_vars; exact .ret (by simp only [join,wrapResult,clock_code,one_run,eq,done])
  | @sub s x k a y n eq u _ ih =>
    subst s
    refine .sub (x:=x) (k:=encode 1 k) ?_ u (ih rfl)
    simp only [join,wrapResult,clock_code,one_run,eq,call]

theorem left_join {mid : E} (e : Local p R (encode i j) a n)
    (tail : Local q R (encode (unary mid (encode c a)) 0) b d) :
    Local (join p mid q) R (encode (encode 0 (encode c i)) j) b (n+d) := by
  generalize h : encode i j = v at e
  induction e generalizing i j with
  | @ret s y n eq =>
    subst_vars
    have q' := right_join tail p mid
    have same : unary (join p mid q) (encode (encode 0 (encode c i)) j) =
        unary (join p mid q) (encode (encode 1 (unary mid (encode c y))) 0) := by
      simp only [join,wrapResult,clock_code,one_run,eq,done]
    cases q' with
    | ret run => exact .ret (same.trans run)
    | sub run ask t =>
      refine .sub (same.trans run) ask ?_
      exact t.weaken (fun _ _ h => h) (Nat.le_add_left _ _)
  | @sub s x k a y n eq u _ ih =>
    subst s
    rw [Nat.succ_add]
    refine .sub (x:=x) (k:=encode 0 (encode c k)) ?_ u (ih tail rfl)
    simp only [join,wrapResult,clock_code,one_run,eq,call]

def Clause.bind (f : Clause u r v) (g : Clause (fun x => encode (u x) (v x)) r w) :
    Clause u r w := by
  let start := pair (constant 0) (pair (.proj 0) f.entry)
  refine ⟨start,join f.turn g.entry g.turn,f.bound+g.bound,?_⟩
  intro x
  simp only [start,clock_code]
  exact left_join (f.ok x) (g.ok x)

def Clause.map (f : Clause u r v) (g : Calc (fun x => encode (u x) (v x)) w) :
    Clause u r w := f.bind g.pure

#print axioms Clause.bind

end StockSponsor.Static
