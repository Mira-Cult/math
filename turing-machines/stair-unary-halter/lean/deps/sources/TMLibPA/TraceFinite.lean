import TMLibPA.TraceBoundary
import TMLibPA.TraceArithmetic

/-! Proof-producing rejection of false closed arm guards, and exact
equality restrictions. All facts are in the existing PA calculus. -/
namespace TMLibPA.TraceFinite
open BeeperPA.Spec.PA BeeperPA.PAControls BeeperPA.PATrace
open TMLibPA.TraceWitness TMLibPA.TraceInduction TMLibPA.TraceOrder
open TMLibPA.TraceCases TMLibPA.TraceBoundary
set_option autoImplicit false

theorem false_to {p : Form} (pFalse : Derives (.imp p Form.bot)) (q : Form) :
    Derives (.imp p q) :=
  imp_syl pFalse (imp_mp_ctx (ex_falso Form.top q) (weaken _ (Derives.eqRefl .zero)))

theorem neg_of_false {p : Form} (pFalse : Derives (.imp p Form.bot)) : Derives (.neg p) :=
  Derives.mp (contrapos pFalse) (Derives.mp (dni Form.top) (Derives.eqRefl .zero))

theorem lt_numeral_false (a b : Nat) (h : b ≤ a) :
    Derives (.neg (.lt (.num a) (.num b))) := by
  induction b with
  | zero => exact Derives.ltZero _
  | succ b ih =>
    have na := ih (by omega)
    have ne := num_neq a b (by omega)
    apply neg_of_false
    exact imp_syl (iff_mp (Derives.ltSucc (.num a) (.num b)))
      (or_elim (Derives.mp (ex_falso _ _) na) (Derives.mp (ex_falso _ _) ne))

theorem negate_closed_eq (x y : Term)
    (hx : x.vars = []) (hy : y.vars = []) (h : x.eval env0 ≠ y.eval env0) :
    Derives (.neg (.eq x y)) :=
  Derives.mp
    (contrapos (imp_syl (TMLibPA.TraceArithmetic.el _ (closed_term_eval _ hx))
      (TMLibPA.TraceArithmetic.er _ (closed_term_eval _ hy))))
    (num_neq _ _ h)

theorem negate_closed_lt (x y : Term)
    (hx : x.vars = []) (hy : y.vars = []) (h : y.eval env0 ≤ x.eval env0) :
    Derives (.neg (.lt x y)) :=
  Derives.mp
    (contrapos (imp_syl (TMLibPA.TraceArithmetic.ll _ (closed_term_eval _ hx))
      (TMLibPA.TraceArithmetic.lr _ (closed_term_eval _ hy))))
    (lt_numeral_false _ _ h)

def eq_guard (goal : Form) (x y : Term) :
    Option (Proof (.imp (.eq x y) goal)) :=
  if goalEq : Form.eq x y = goal then some ⟨goalEq ▸ imp_id (.eq x y)⟩
  else if c : x.vars = [] ∧ y.vars = [] ∧ x.eval env0 ≠ y.eval env0 then
    some ⟨Derives.mp (ex_falso _ _) (negate_closed_eq x y c.1 c.2.1 c.2.2)⟩
  else none

def lt_guard (goal : Form) (x y : Term) : Option (Proof (.imp (.lt x y) goal)) :=
  if goalEq : Form.lt x y = goal then some ⟨goalEq ▸ imp_id (.lt x y)⟩
  else if c : x.vars = [] ∧ y.vars = [] ∧ y.eval env0 ≤ x.eval env0 then
    some ⟨Derives.mp (ex_falso _ _) (negate_closed_lt x y c.1 c.2.1 c.2.2)⟩
  else none

/-- Closed-guard checker for effect branches. Computation picks the
proof, but cannot mint it: each branch returns a typed Hilbert proof. -/
def effect (goal : Form) (p : PosForm) : Option (Proof (.imp p.toForm goal)) :=
  match p with
  | .top => none
  | .bot => some ⟨false_to (imp_id _) _⟩
  | .eq x y => eq_guard goal x y
  | .lt x y => lt_guard goal x y
  | .and l r =>
    match effect goal l with
    | some h => some ⟨imp_syl (and_left _ _) h.down⟩
    | none => (effect goal r).map fun h => ⟨imp_syl (and_right _ _) h.down⟩
  | .or l r => do
    let a ← effect goal l
    let b ← effect goal r
    some ⟨or_elim a.down b.down⟩
  | .ex x r =>
    if h : x ∉ goal.freeVars then
      (effect goal r).map fun p => ⟨ex_close x h p.down⟩
    else none
  | .bEx x t r =>
    if h : x ∉ goal.freeVars then
      (effect goal r).map fun p => ⟨ex_close x h (imp_syl
        (and_right (.lt (.var x) t) r.toForm) p.down)⟩
    else none
  | .bAll _ _ _ => none

theorem proved {goal : Form} {p : PosForm} (ok : (effect goal p).isSome = true) :
    Derives (.imp p.toForm goal) := ((effect goal p).get ok).down

theorem restrict (p : Form) (x : Nat) (v : Term) (safe : SafeSubst x v p) :
    Derives (.imp (.eq (.var x) v) (.imp p (p.subst x v))) := by
  have e := Derives.eqSubst x (.var x) v p (safeSubst_var_self _ _) safe
  rwa [form_subst_var_self] at e

end TMLibPA.TraceFinite
