import OrdinalAnalysisExamples.GoodsteinNumerics
import OrdinalAnalysisAdaptersPAMathlib436.Fundamental

/-! Block presentation of the published RawE0 repeated-summand CNF.
The block syntax is only a means of retaining the finite positional
coefficient and proving correctness of the ordinary natural valuation.
Its ordinal interpretation is literally the existing RawE0.value. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein
open BeeperPA.Ordinal
open _root_.Ordinal
open scoped _root_.Ordinal

inductive BlockTerm where
  | zero
  | block (e : BlockTerm) (d : Nat) (r : BlockTerm)
  deriving Repr, DecidableEq
namespace BlockTerm

def prepend (e : RawE0) : Nat → RawE0 → RawE0
  | 0,r => r
  | d+1,r => .cons e (prepend e d r)

def raw : BlockTerm → RawE0
  | zero => .zero
  | block e d r => prepend (raw e) d (raw r)

noncomputable def ord (t : BlockTerm) : Ordinal.{0} := t.raw.value

def eval (b : Nat) : BlockTerm → Nat
  | zero => 0
  | block e d r => b^(eval b e)*d + eval b r

theorem prepend_value (e : RawE0) (d : Nat) (r : RawE0) :
    (prepend e d r).value = ω^e.value*(d : Ordinal.{0})+r.value := by
  induction d with
  | zero => simp [prepend]
  | succ d ih =>
    change ω^e.value+(prepend e d r).value= _
    rw [ih,show d+1=1+d by omega,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_assoc]

theorem ord_block (e r : BlockTerm) (d : Nat) :
    (block e d r).ord = ω^e.ord*(d : Ordinal.{0})+r.ord :=
  prepend_value e.raw d r.raw

@[simp] theorem ord_zero : (zero : BlockTerm).ord=0 := rfl

noncomputable def Valid (b : Nat) : BlockTerm → Prop
  | zero => True
  | block e d r => Valid b e ∧ 0<d ∧ d<b ∧ Valid b r ∧ r.ord<ω^e.ord

theorem validGrow {b c : Nat} (le : b≤c) (t : BlockTerm) : Valid b t → Valid c t := by
  induction t with
  | zero => intro _; trivial
  | block e d r ie ir =>
    intro h
    exact ⟨ie h.1,h.2.1,h.2.2.1.trans_le le,ir h.2.2.2.1,h.2.2.2.2⟩

theorem ordLower (b : Nat) (e r : BlockTerm) (d : Nat) (h : Valid b (.block e d r)) :
    ω^e.ord ≤ (block e d r).ord := by
  rw [ord_block]
  have one : (1 : Ordinal.{0}) ≤ (d : Ordinal.{0}) := by exact_mod_cast h.2.1
  calc
    ω^e.ord = ω^e.ord*1 := by simp
    _ ≤ ω^e.ord*(d : Ordinal.{0}) := mul_le_mul_right one _
    _ ≤ _ := le_self_add

theorem ordCoeffUpper (b : Nat) (e r : BlockTerm) (d : Nat) (h : Valid b (.block e d r)) :
    (block e d r).ord < ω^e.ord*((d+1 : Nat) : Ordinal.{0}) := by
  rw [ord_block,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  exact add_lt_add_right h.2.2.2.2 _

theorem ordHeadUpper (b : Nat) (e r : BlockTerm) (d : Nat) (h : Valid b (.block e d r)) :
    (block e d r).ord < ω^(e.ord+1) := by
  apply (ordCoeffUpper b e r d h).trans_le
  rw [opow_add_one]
  exact mul_le_mul_right ((natCast_lt_omega0 _).le) _

theorem evalLower {b : Nat} (e r : BlockTerm) (d : Nat) (h : Valid b (.block e d r)) :
    b^(e.eval b) ≤ (block e d r).eval b := by
  change _ ≤ _ * _ + _
  have m := Nat.mul_le_mul_left (b^e.eval b) h.2.1
  simp only [Nat.mul_one] at m
  exact m.trans (Nat.le_add_right _ _)

theorem ordPos {b : Nat} (e r : BlockTerm) (d : Nat) (h : Valid b (.block e d r)) :
    0 < (block e d r).ord := (opow_pos _ omega0_pos).trans_le (ordLower b e r d h)

theorem evalPos {b : Nat} (hb : 1<b) (e r : BlockTerm) (d : Nat) (h : Valid b (.block e d r)) :
    0 < (block e d r).eval b := (Nat.pow_pos (by omega : 0<b)).trans_le (evalLower e r d h)

#print axioms ordHeadUpper
#print axioms validGrow
end BlockTerm
end OrdinalProperties.Goodstein
