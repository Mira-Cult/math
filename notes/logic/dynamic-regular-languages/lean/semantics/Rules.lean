import Mathlib.Computability.DFA

/-! Every unary update has a single bound position. The answer sees only the edited
slot. All right-hand sides use the old bits. -/

namespace OnePosition
open scoped Classical
noncomputable section

abbrev V := Bool ⊕ Fin 1
inductive Formula (U V : Type)
  | yes
  | atom (u : U) (x : V)
  | before (x y : V)
  | neg (p : Formula U V)
  | conj (p q : Formula U V)

variable {α U V' : Type} {n : ℕ}
def holds (b : Fin n → U → Bool) (env : V' → Fin n) : Formula U V' → Prop
  | .yes => True
  | .atom u z => b (env z) u = true
  | .before x y => env x < env y
  | .neg p => ¬ holds b env p
  | .conj p q => holds b env p ∧ holds b env q

structure Rules (α U : Type) where
  init : U → Bool
  emptyAnswer : Bool
  change : Option α → U → Formula U V
  answer : Option α → Formula U Unit

abbrev State (U : Type) (n : ℕ) := (Fin n → U → Bool) × Bool
def values (x i w : Fin n) : V → Fin n
  | .inl false => x
  | .inl true => i
  | .inr _ => w

def step (P : Rules α U) (s : State U n) (e : Fin n × Option α) : State U n :=
  (fun x u => decide (∃ w : Fin n, holds s.1 (values x e.1 w) (P.change e.2 u)),
   decide (holds s.1 (fun _ => e.1) (P.answer e.2)))

def run (P : Rules α U) (es : List (Fin n × Option α)) : State U n :=
  es.foldl (step P) (fun _ => P.init, P.emptyAnswer)

def compressed (es : List (Fin n × Option α)) : List α :=
  (List.ofFn (es.foldl (fun old e j => if j = e.1 then e.2 else old j)
      (fun _ => (none : Option α)))).filterMap id

def One (L : Language α) :=
  ∃ U : Type, Finite U ∧ ∃ P : Rules α U,
    ∀ n : ℕ, ∀ es : List (Fin n × Option α), (run P es).2 = true ↔ compressed es ∈ L

end
end OnePosition
