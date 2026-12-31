import NativeLongAskMacroReceipt

/-! Actual evaluation traces of native selected source reductions.
The stream supplies the next chronological reply, not an arbitrary
address. By explicit indices the composed trace cannot skip or reuse
a reply. Private reductions leave the index unchanged. -/
namespace NativeQuery.NativeStreamTrace
open NativeLongAsk NativeLazyReceipt

inductive Trace (r : Nat → Nat) : Nat → Term → Nat → Term → Prop where
  | refl (i : Nat) (t : Term) : Trace r i t i t
  | silent {i t u j v} : Selected t none u → Trace r i u j v → Trace r i t j v
  | ask {i t u j v} : Selected t (some (r i)) u → Trace r (i+1) u j v → Trace r i t j v

theorem traceTrans {r i j k t u v}
    (h : Trace r i t j u) (h' : Trace r j u k v) : Trace r i t k v := by
  induction h with
  | refl => exact h'
  | silent e t ih => exact .silent e (ih h')
  | ask e t ih => exact .ask e (ih h')

theorem fromSilent {r i t u} (h : Silent t u) : Trace r i t i u := by
  induction h with
  | refl => exact .refl _ _
  | step e h ih => exact .silent e ih

theorem appLeft {r i j t u} (h : Trace r i t j u) (a : Term) :
    Trace r i (.app t a) j (.app u a) := by
  induction h with
  | refl => exact .refl _ _
  | silent e h ih => exact .silent (.appL e) ih
  | ask e h ih => exact .ask (.appL e) ih

theorem appRight {r i j t u} (f : Term) (hf : Value f) (h : Trace r i t j u) :
    Trace r i (.app f t) j (.app f u) := by
  induction h with
  | refl => exact .refl _ _
  | silent e h ih => exact .silent (.appR hf e) ih
  | ask e h ih => exact .ask (.appR hf e) ih

theorem specTrace {r i j t u} (h : Trace r i t j u) (a : Ty) :
    Trace r i (.spec t a) j (.spec u a) := by
  induction h with
  | refl => exact .refl _ _
  | silent e h ih => exact .silent (.spec e) ih
  | ask e h ih => exact .ask (.spec e) ih

theorem askTrace {r i j t u} (h : Trace r i t j u) :
    Trace r i (.ask t) j (.ask u) := by
  induction h with
  | refl => exact .refl _ _
  | silent e h ih => exact .silent (.ask e) ih
  | ask e h ih => exact .ask (.ask e) ih

theorem betaTrace {r i a b x} (hx : Value x) :
    Trace r i (.app (.lam a b) x) i (b.plug x) :=
  .silent (.beta hx) (.refl _ _)

theorem typeBetaTrace {r i k b a} :
    Trace r i (.spec (.gen k b) a) i (b.tyPlug a) :=
  .silent (.typeBeta _ _ _) (.refl _ _)

theorem askReply {r : Nat → Nat} {i f} (hf : Value f) :
    Trace r i (.ask f) (i+1) (.app f (numeral (r i))) :=
  .ask (.reply _ hf) (.refl _ _)

theorem indexMono {r i j t u} (h : Trace r i t j u) : i ≤ j := by
  induction h with
  | refl => exact Nat.le_refl _
  | silent _ _ ih => exact ih
  | ask _ _ ih => omega

/-- The elapsed numerical prefix is exact. This alternative receipt
representation is useful for passing traces to an arbitrary continuation. -/
inductive LabeledTrace : Term → List Nat → Term → Prop where
  | refl (t) : LabeledTrace t [] t
  | silent {t u v es} : Selected t none u → LabeledTrace u es v → LabeledTrace t es v
  | ask {t u v n es} : Selected t (some n) u → LabeledTrace u es v → LabeledTrace t (n::es) v

def replies (r : Nat → Nat) (i : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => r i :: replies r (i+1) n

theorem exactReplies {r i j t u} (h : Trace r i t j u) :
    LabeledTrace t (replies r i (j-i)) u := by
  induction h with
  | refl => simp [replies]; exact .refl _
  | silent e h ih => exact .silent e ih
  | ask e h ih =>
    rename_i i t u j v
    have hm := indexMono h
    rw [show j-i = (j-(i+1))+1 from by omega]
    exact .ask e ih

#print axioms traceTrans
#print axioms exactReplies
end NativeQuery.NativeStreamTrace
