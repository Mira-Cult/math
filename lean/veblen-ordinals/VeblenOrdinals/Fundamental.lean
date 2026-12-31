import VeblenOrdinals.Syntax

/-! Intrinsic successor and limit syntax, and the structural tower converging
to the Feferman-Schütte ordinal. -/
set_option autoImplicit false
namespace VeblenNotation
open Ordinal Order
open scoped Ordinal

def Raw.one : Raw := .add .zero .zero .zero

@[simp] theorem Raw.one_value : Raw.one.value = 1 := by simp [Raw.one, Raw.value]
theorem Raw.one_normal : Raw.one.Normal := by
  simp [Raw.one, Raw.Normal, Raw.value, Raw.head]

theorem Raw.zero_value_iff (t : Raw) : t.value = 0 ↔ t = .zero := by
  cases t with
  | zero => simp [Raw.value]
  | add a b t => exact ⟨fun h => False.elim (Raw.value_pos a b t |>.ne' h), fun h => by cases h⟩

theorem veblen_one_iff (a b : Ordinal.{0}) : veblen a b = 1 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h0 : veblen (0 : Ordinal.{0}) 0 = 1 := by simp
    have ha : veblen a 0 ≤ 1 := h ▸ (veblen_right_strictMono a).monotone zero_le
    have ha' : a ≤ 0 := veblen_zero_le_veblen_zero.mp (h0 ▸ ha)
    have ea : a = 0 := le_antisymm ha' zero_le
    have eb : b = 0 := (veblen_injective (0 : Ordinal.{0})) (by rw [h0,←ea]; exact h)
    exact ⟨ea,eb⟩
  · rintro ⟨rfl,rfl⟩
    simp

theorem veblen_limit_iff (a b : Ordinal.{0}) : IsSuccLimit (veblen a b) ↔ a ≠ 0 ∨ b ≠ 0 := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    rcases hn with ⟨rfl,rfl⟩
    have h1 : IsSuccLimit (1 : Ordinal.{0}) := by simpa using h
    have hh := h1.succ_lt (show (0 : Ordinal.{0}) < 1 from zero_lt_one)
    simp at hh
  · intro h
    have hp : 1 ≤ veblen a b := (by simpa using Order.succ_le_of_lt (veblen_pos : 0 < veblen _ _))
    have hne : veblen a b ≠ 1 := by
      intro eq
      have hc := (veblen_one_iff a b).mp eq
      rcases h with h|h
      · exact h hc.1
      · exact h hc.2
    exact isSuccLimit_of_isPrincipal_add (lt_of_le_of_ne hp hne.symm) (principal a b)

/-- Nonzero limit iff the final principal summand is not 1. -/
def Raw.limitCheck : Raw → Bool
  | .zero => false
  | .add a b .zero => !(a == .zero && b == .zero)
  | .add _ _ (.add a b t) => limitCheck (.add a b t)

theorem Raw.limitCheck_exact (t : Raw) : t.limitCheck = true ↔ IsSuccLimit t.value := by
  induction t with
  | zero => simp [Raw.limitCheck,Raw.value]
  | add a b t ia ib it =>
    cases t with
    | zero =>
      simp only [Raw.limitCheck,Raw.value,add_zero,veblen_limit_iff]
      by_cases ha : a = .zero <;> by_cases hb : b = .zero <;> simp [ha,hb,Raw.zero_value_iff]
    | add c d u =>
      change (.add c d u : Raw).limitCheck = true ↔ IsSuccLimit (veblen a.value b.value + (.add c d u : Raw).value)
      rw [it,isSuccLimit_add_iff]
      simp only [(Raw.value_pos c d u).ne',false_and,or_false]

/-- Append the unit principal, not a semantic choice of predecessor. -/
def Raw.succ : Raw → Raw
  | .zero => .one
  | .add a b t => .add a b t.succ

theorem Raw.succ_value (t : Raw) : t.succ.value = t.value + 1 := by
  induction t with
  | zero => simp [Raw.succ, Raw.value]
  | add a b t ia ib it =>
    simp only [Raw.succ,Raw.value,it,add_assoc]

theorem Raw.succ_head (t : Raw) : t.succ.head = t.head ∨ t.succ.head = 1 := by
  cases t with
  | zero => right; simp [Raw.succ,Raw.one,Raw.head,Raw.value]
  | add => exact Or.inl rfl

theorem Raw.succ_normal (t : Raw) (h : t.Normal) : t.succ.Normal := by
  induction t with
  | zero => exact Raw.one_normal
  | add a b t ia ib it =>
    rcases h with ⟨ha,hb,ht,harg,hh⟩
    refine ⟨ha,hb,it ht,harg,?_⟩
    rcases Raw.succ_head t with h|h
    · rw [h]; exact hh
    · rw [h]; exact (by simpa using Order.succ_le_of_lt (veblen_pos : 0 < veblen _ _))

theorem Raw.succ_below_limit {a b : Raw} (h : a.value < b.value) (hl : b.limitCheck=true) :
    a.succ.value < b.value := by
  rw [Raw.succ_value,←succ_eq_add_one]
  exact ((Raw.limitCheck_exact b).mp hl).succ_lt h

/-- The canonical fixed-point iteration generating Γ₀, with no roster of
individual normal forms and no proofs in its generator. -/
def gammaStage : Nat → Raw
  | 0 => .zero
  | n+1 => (gammaStage n).applyVeblen .zero

theorem gammaStage_normal (n : Nat) : (gammaStage n).Normal := by
  induction n with
  | zero => trivial
  | succ n ih => exact (Raw.applyVeblen_exact ih (b:=.zero) trivial).1

theorem gammaStage_value (n : Nat) :
    (gammaStage n).value = (fun a : Ordinal.{0} => veblen a 0)^[n] 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gammaStage, (Raw.applyVeblen_exact (gammaStage_normal n) (b:=.zero) trivial).2,
      Raw.value, ih, Function.iterate_succ_apply']

theorem gammaStage_step (n : Nat) : (gammaStage n).value < (gammaStage (n+1)).value := by
  induction n with
  | zero => rw [gammaStage_value,gammaStage_value]; simp
  | succ n ih =>
    have hs (m : Nat) : (gammaStage (m+1)).value=veblen (gammaStage m).value 0 := (Raw.applyVeblen_exact (gammaStage_normal m) (b:=.zero) trivial).2
    calc
      (gammaStage (n+1)).value = veblen (gammaStage n).value 0 := hs n
      _ < veblen (gammaStage (n+1)).value 0 := veblen_zero_strictMono ih
      _ = (gammaStage (n+1+1)).value := (hs (n+1)).symm

theorem gammaStage_cofinal (a : Ordinal.{0}) (ha : a < Γ₀) :
    ∃ n : Nat, a < (gammaStage n).value := by
  obtain ⟨n,hn⟩ := lt_gamma_zero.mp ha
  exact ⟨n, gammaStage_value n ▸ hn⟩

#print axioms Raw.limitCheck_exact
#print axioms Raw.succ_value
#print axioms Raw.succ_normal
#print axioms gammaStage_cofinal
end VeblenNotation
