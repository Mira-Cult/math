import ArithmeticCoding.Primitive
import ArithmeticCoding.Pairing

/-! # Injective syntax coding of arity-indexed PR terms. -/
namespace Aperture.PRA.Object
open Bridge Batch

theorem encodeInj {a b c d : Nat} : encode a b = encode c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have e := congrArg decode h
    simpa only [decoded,Prod.mk.injEq] using e
  · rintro ⟨rfl,rfl⟩; rfl

def arrayCode : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | _+1, v => encode (v 0) (arrayCode (fun i => v i.succ))

theorem arrayInj {k} {v w : Fin k → Nat} (h : arrayCode v = arrayCode w) :
    ∀ i, v i = w i := by
  induction k with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    rw [arrayCode,arrayCode,encodeInj] at h
    exact Fin.cases h.1 (ih h.2)

def prCode {k} : PR k → Nat
  | .zero => encode 0 0
  | .succ => encode 1 0
  | .proj i => encode 2 i.val
  | @PR.comp _ m f g => encode 3 (encode m
      (encode (prCode f) (arrayCode fun i => prCode (g i))))
  | .recN b r => encode 4 (encode (prCode b) (prCode r))

theorem prInjAux {k} (f : PR k) :
    ∀ {l} (g : PR l), k = l → prCode f = prCode g → HEq f g := by
  induction f <;> intro l g arity same <;> cases g <;>
    simp (config := { decide := true }) only [prCode,encodeInj,false_and] at same
  all_goals try contradiction
  case zero.zero => subst_vars; rfl
  case succ.succ => rfl
  case proj.proj =>
    subst_vars
    exact heq_of_eq (congrArg PR.proj (Fin.ext same.2))
  case comp.comp ih ihs _ _ _ =>
    obtain ⟨_,e,h,t⟩ := same
    subst_vars
    have a := eq_of_heq (ih _ rfl h)
    have b := funext fun i => eq_of_heq (ihs i _ rfl (arrayInj t i))
    subst_vars; rfl
  case recN.recN ih is _ _ _ =>
    have := Nat.succ.inj arity
    subst_vars
    have b := eq_of_heq (ih _ rfl same.2.1)
    have r := eq_of_heq (is _ rfl same.2.2)
    subst_vars; rfl

theorem prInj {k} {f g : PR k} (h : prCode f = prCode g) : f = g :=
  eq_of_heq (prInjAux f g rfl h)

end Aperture.PRA.Object
