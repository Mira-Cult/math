import SourceProofTransport.Sponsor.StockSponsorSequential
/-!
**Search terms** · compiled provider subroutines | primitive recursive stack |
static descent bound | nested provider calls | measured recursion

The control stack holds only saved continuations. An empty stack freezes
the answer. Each subcall costs one push and its own smaller computation.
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


def state (k y : Nat) := encode k y
def push (s k : Nat) := encode s k + 1
def launch (entry : E) (x k : Nat) := state (push (unary entry x) k) 0

def tick (entry turn : E) : E :=
  let s : E := .proj 0
  let k := left s
  let result := one turn (pair (hd k) (right s))
  let p := left result
  let v := right result
  chooseZero k s
    (chooseZero p (pair (tl k) v)
      (pair (consCode (one entry (one pred p)) (consCode v (tl k))) (constant 0)))

theorem idle (entry turn : E) (a : Nat) : unary (tick entry turn) (state 0 a) = state 0 a := by
  simp only [tick,state,clock_code]

variable {entry turn : E}

theorem returned (entry : E) (q : unary turn (encode i j) = done a) (k : Nat) :
    unary (tick entry turn) (state (push i k) j) = state k a := by
  simp only [tick,state,push,clock_code,one_run,q,done]

theorem issued (entry : E) (q : unary turn (encode i j) = call a b) (k : Nat) :
    unary (tick entry turn) (state (push i k) j) = launch entry a (push b k) := by
  simp only [tick,state,push,clock_code,one_run,q,call,launch,Aperture.Code.runPred]

def Steps (p : E) (s t n : Nat) := ∃ m ≤ n, walk (unary p) s m = t

variable {p : E}

theorem Steps.trans (e : Steps p a b i) (f : Steps p b c j) : Steps p a c (i+j) := by
  obtain ⟨m,h,rfl⟩ := e
  obtain ⟨k,q,rfl⟩ := f
  refine ⟨m+k,Nat.add_le_add h q,?_⟩
  clear q
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (unary p) ih

theorem Steps.pad (e : Steps p a b i) (h : i ≤ j) : Steps p a b j := by
  obtain ⟨m,l,e⟩ := e
  exact ⟨m,Nat.le_trans l h,e⟩

theorem Steps.pre (e : Steps p a b i) (step : unary p c = a) : Steps p c b (i+1) := by
  obtain ⟨m,l,e⟩ := e
  exact ⟨m+1,Nat.succ_le_succ l,by rw [← walkAfterFirst,step,e]⟩

theorem clause_run {R : Nat → Nat → Prop} (e : Local turn R (encode i j) a n)
    (sub : ∀ x y, R x y → ∀ k, Steps (tick entry turn) (launch entry x k) (state k y) d)
    (k : Nat) :
    Steps (tick entry turn) (state (push i k) j) (state k a) (1+n*(d+1)) := by
  generalize h : encode i j = v at e
  induction e generalizing i j with
  | ret run =>
    subst_vars
    exact ⟨1,Nat.le_add_right _ _,returned entry run k⟩
  | @sub s x u b y n run ok _ ih =>
    subst s
    have child := sub x b ok (push u k)
    have both := (child.trans (ih rfl)).pre (issued entry run k)
    exact both.pad (by rw [Nat.succ_mul]; omega)

#print axioms clause_run

end StockSponsor.Static
