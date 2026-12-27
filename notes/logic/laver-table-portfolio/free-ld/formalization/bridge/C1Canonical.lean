import Lean
import C1Interpolation
import C1Elementarity
import C1DirectLimit

namespace C1Canonical
open C1Interpolation
open C1DirectLimit

-- Equational congruence on literal free one-generator terms.
inductive LDEq : Term → Term → Prop where
  | refl (a : Term) : LDEq a a
  | symm {a b : Term} : LDEq a b → LDEq b a
  | trans {a b c : Term} : LDEq a b → LDEq b c → LDEq a c
  | app {a b c d : Term} : LDEq a c → LDEq b d → LDEq (.app a b) (.app c d)
  | ld (a b c : Term) : LDEq (.app a (.app b c)) (.app (.app a b) (.app a c))

def termSetoid : Setoid Term :=
  ⟨LDEq, ⟨LDEq.refl, LDEq.symm, LDEq.trans⟩⟩

def FreeLD := Quotient termSetoid
def word (t : Term) : FreeLD := Quotient.mk _ t
def freeX : FreeLD := word .x
def freeMul (a b : FreeLD) : FreeLD :=
  Quotient.liftOn₂ a b (fun p q => word (.app p q))
    (fun _ _ _ _ hp hq => Quotient.sound (LDEq.app hp hq))
theorem freeMul_word (a b : Term) :
    freeMul (word a) (word b) = word (.app a b) := rfl

theorem free_ld (a b c : FreeLD) :
    freeMul a (freeMul b c) = freeMul (freeMul a b) (freeMul a c) := by
  induction a using Quotient.inductionOn with
  | _ a' =>
    induction b using Quotient.inductionOn with
    | _ y =>
      induction c using Quotient.inductionOn with
      | _ z => exact Quotient.sound (LDEq.ld a' y z)

theorem free_eval (t : Term) : Term.eval freeMul freeX t = word t := by
  induction t with
  | x => rfl
  | app a b ia ib =>
    change freeMul (Term.eval freeMul freeX a) (Term.eval freeMul freeX b) = _
    rw [ia,ib,freeMul_word]

theorem free_coverage (a : FreeLD) : ∃ t, Term.eval freeMul freeX t = a := by
  induction a using Quotient.inductionOn with
  | _ t => exact ⟨t,free_eval t⟩

-- The one-generator quotient really is free: evaluations descend.
universe u
variable {α : Type u}
variable (op : α → α → α)
variable (ld : ∀ a b c : α, op a (op b c) = op (op a b) (op a c))

include ld in
theorem eval_congr (x : α) {a b : Term} (h : LDEq a b) :
    Term.eval op x a = Term.eval op x b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | app _ _ ih1 ih2 => simp [Term.eval, ih1, ih2]
  | ld => exact ld _ _ _

include ld in
def freeDesc (x : α) : FreeLD → α :=
  Quotient.lift (Term.eval op x) (fun _ _ h => eval_congr op ld x h)

theorem freeDesc_x (x : α) : freeDesc op ld x freeX = x := rfl
theorem freeDesc_mul (x : α) (a b : FreeLD) :
    freeDesc op ld x (freeMul a b) = op (freeDesc op ld x a) (freeDesc op ld x b) := by
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b => rfl

theorem freeDesc_unique (x : α) (g : FreeLD → α)
    (gx : g freeX = x) (gh : ∀ a b, g (freeMul a b) = op (g a) (g b)) :
    g = freeDesc op ld x := by
  funext a
  obtain ⟨t,h⟩ := free_coverage a
  rw [← h, free_eval]
  clear h
  induction t with
  | x => exact gx
  | app a b ia ib =>
    change g (freeMul (word a) (word b)) = _
    rw [gh,ia,ib]
    exact (freeDesc_mul op ld x (word a) (word b)).symm

-- Canonical repeated left translation by the free generator.
def step : Nat → FreeLD → FreeLD := fun _ a => freeMul freeX a
theorem step_hom (i : Nat) (a b : FreeLD) :
    step i (freeMul a b) = freeMul (step i a) (step i b) :=
  free_ld freeX a b

def C1 := Limit step
def cMul : C1 → C1 → C1 := mul step freeMul step_hom
def gen (i : Nat) : C1 := incl step i freeX
theorem c_ld (a b c : C1) :
    cMul a (cMul b c) = cMul (cMul a b) (cMul a c) :=
  limit_ld step freeMul step_hom free_ld a b c
theorem gen_square (i : Nat) : gen i = cMul (gen (i+1)) (gen (i+1)) := by
  unfold gen cMul
  rw [incl_mul]
  have h := incl_advance step (Nat.le_succ i) freeX
  have he : trans step i (i+1) freeX = freeMul freeX freeX := by
    have hs : i+1-i=1 := by omega
    simp [C1DirectLimit.trans,hs,advance,step]
  rw [he] at h
  exact h

theorem incl_eval (i : Nat) (t : Term) :
    Term.eval cMul (gen i) t = incl step i (Term.eval freeMul freeX t) := by
  induction t with
  | x => rfl
  | app a b ia ib =>
    change cMul (Term.eval cMul (gen i) a) (Term.eval cMul (gen i) b) =
      incl step i (freeMul (Term.eval freeMul freeX a) (Term.eval freeMul freeX b))
    rw [ia,ib]
    exact incl_mul step freeMul step_hom i _ _

theorem c_coverage (a : C1) :
    ∃ i t, Term.eval cMul (gen i) t = a := by
  obtain ⟨i,x,hx⟩ := exists_at step a
  obtain ⟨t,ht⟩ := free_coverage x
  exact ⟨i,t,by rw [incl_eval,ht,hx]⟩

theorem c_interpolation (a b : C1) :
    ∃ r c : C1, cMul r r = a ∧ cMul r c = b :=
  shared_square_root_of_coverage cMul c_ld gen gen_square c_coverage a b

-- The known mathematical free-LD left cancellation theorem remains an
-- explicit hypothesis, not a Lean proof in this module.
def FreeCancellation : Prop :=
  ∀ a b c : FreeLD, freeMul a b = freeMul a c → b = c

theorem step_inj (hc : FreeCancellation) (i : Nat) :
    Function.Injective (step i) :=
  fun _ _ h => hc freeX _ _ h

theorem c_cancel (hc : FreeCancellation) (a b c : C1) :
    cMul a b = cMul a c → b = c :=
  limit_cancel step (step_inj hc) freeMul step_hom hc a b c

theorem canonical_elementary (hc : FreeCancellation) {n : Nat}
    (f : C1Elementarity.Formula n) (z : C1) (env : Fin n → C1) :
    C1Elementarity.Formula.sat cMul (C1Elementarity.applyEnv cMul z env) f ↔
    C1Elementarity.Formula.sat cMul env f :=
  C1Elementarity.elementary_of_chain cMul c_ld (c_cancel hc) gen gen_square c_coverage f z env

#print axioms freeDesc_unique
#print axioms c_interpolation
#print axioms canonical_elementary
end C1Canonical

