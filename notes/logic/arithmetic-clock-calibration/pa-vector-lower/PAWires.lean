import PAPlug
/-! Two designated free variables; all other names move past the
surrounding predicate. 64–66 are the ports, 20–21 the receiving axis. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib

namespace Remap

def Clean (p : PA.Form) := ∀ i ∈ p.freeVars, i = 0 ∨ i = 1

def above (m : Nat) : PA.Form → Prop
  | .eq _ _ | .lt _ _ => True
  | .neg p => above m p
  | .imp p q => above m p ∧ above m q
  | .all x p => m ≤ x ∧ above m p

theorem cleanUnder (s : Nat → Nat) (p : PA.Form)
    (f : Clean p) (i : Nat) (h : i ∈ (expr s p).freeVars) :
    i = s 0 ∨ i = s 1 := by
  obtain ⟨j,l,rfl⟩ := freeExpr h
  rcases f _ l with rfl|rfl <;> simp

theorem highSafe {m : Nat} {p : PA.Form} (v : above m p) (x : Nat) (t : Term)
    (h : ∀ i ∈ t.vars, i < m) : PA.SafeSubst x t p := by
  induction p with
  | imp _ _ a b => exact ⟨a v.1,b v.2⟩
  | neg _ a => exact a v
  | all y _ a => exact .inr ⟨fun n => Nat.not_lt_of_ge v.1 (h y n),a v.2⟩
  | _ => trivial

def wire (k a b : Nat) (i : Nat) := if i=0 then a else if i=1 then b else k+i

theorem same (k : Nat) : wire k k (k+1) = vars k := by
  funext i; unfold wire vars
  grind

theorem wireEval (s : Nat → Nat) (ρ : Env) (t : Term) :
    (term s t).eval ρ = t.eval (fun i => ρ (s i)) := by
  induction t <;> simp [term,Term.eval, *]

theorem exprEval (s : Nat → Nat) (h : ∀ i j, s i = s j → i = j) (ρ : Env) (p : PA.Form) :
    (expr s p).holds ρ ↔ p.holds (fun i => ρ (s i)) := by
  induction p generalizing ρ with
  | all x q e =>
    simp only [expr,PA.Form.holds]
    apply forall_congr'
    intro n
    rw [e]
    have a : (fun i => (ρ.update (s x) n) (s i)) =
        Env.update (fun i => ρ (s i)) x n := by
      funext i; simp [Env.update,show s i = s x ↔ i=x from ⟨h _ _,congrArg _⟩]
    rw [a]
  | _ => simp [expr,wireEval,PA.Form.holds, *]

variable {k a b x y : Nat} {p : PA.Form}

theorem highWire (k a b : Nat) (u : above 2 p) :
    above (k+2) (expr (wire k a b) p) := by
  induction p with
  | imp _ _ l r => exact ⟨l u.1,r u.2⟩
  | neg _ l => exact l u
  | all i _ l =>
    have w := u.1
    exact ⟨by simp [wire,show i ≠ 0 by omega,show i ≠ 1 by omega,w],l u.2⟩
  | _ => trivial

theorem safeWire (a b : Nat) (u : above 2 p) (x : Nat)
    (l : y < k+2) : SafeSubst x (V y) (lift (expr (wire k a b) p)) := by
  apply (lift_safe ..).mpr
  apply highSafe (highWire k a b u)
  simpa [Term.vars,V] using l

theorem replaceWire (a b : Nat) (u : above 2 p) (y : Nat)
    (l : x < k+2) :
    (lift (expr (wire k a b) p)).subst x (V y) =
      lift (expr (wire k (if a=x then y else a) (if b=x then y else b)) p) := by
  let f := wire k a b
  let g := wire k (if a=x then y else a) (if b=x then y else b)
  have e (i : Nat) : (if f i=x then y else f i) = g i := by
    by_cases m : i=0
    · simp [f,g,wire,m]
    by_cases n : i=1
    · simp [f,g,wire,n]
    simp [f,g,wire,m,n,show k+i ≠ x by omega]
  have r (t : Term) : (term f t).subst x (V y) = term g t := by
    induction t with
    | zero => rfl
    | var i =>
      rw [term,term,←e i,Term.subst]
      split <;> rfl
    | mul _ _ l h | add _ _ l h => simp [Term.subst,term,l,h]
    | succ _ h => exact congrArg Term.succ h
  change (lift (expr f p)).subst x (V y) = lift (expr g p)
  induction p with
  | eq _ _ | lt _ _ => simp [lift,expr,Form.subst,r]
  | imp _ _ h z => simp [lift,expr,Form.subst,h u.1,z u.2]
  | neg _ h => exact congrArg Form.neg (h u)
  | all i _ h =>
    have i2 := u.1
    have n : f i ≠ x := by
      simp [f,wire,show i ≠ 0 by omega,show i ≠ 1 by omega];omega
    have w : f i=g i := by simpa [n] using e i
    simp [lift,expr,Form.subst,n,h u.2,w.symm]

def peg (k : Nat) := expr (wire k 64 65)

theorem pegClean (k : Nat) (h : Clean p) :
    ∀ i ∈ (peg k p).freeVars, i=64 ∨ i=65 := cleanUnder _ _ h

theorem pegSafe (u : above 2 p) (l : 66 < k) :
    ∀ n t, (∀ i ∈ t.vars, i < 64) → PA.SafeSubst n t (peg k p) :=
  fun n t q => highSafe (highWire k _ _ u) n t (fun i a => Nat.lt_trans (q i a) (by omega))

theorem pegEval (l : 66 < k) (ρ : Env) (p : PA.Form) :
    (peg k p).holds ρ ↔ p.holds (fun i => ρ (wire k 64 65 i)) :=
  exprEval _ (by intro i j; unfold wire; grind) _ _

end Remap
end PALogic.Spec.PA.Unary.Fib
