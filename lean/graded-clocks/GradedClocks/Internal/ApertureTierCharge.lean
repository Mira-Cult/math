import GradedClocks.Internal.ApertureTierTolls

/-! The exact joint reader + CPS charge on the *original* addressed
typing. False scans hereditary requests, true scans grade. The second
flag is true when the value goes directly under a binder or instance
and has no intervening runtime return wrapper. -/
namespace Aperture.Tier.Native.Ask
open Pure.Oracle (E IsValue raw)
open Meter
variable {Γ : List Ty} {m n : E} {a b : Ty} {g j : Nat}

def height (a : Ty) := weight (write a)
def shelf (a : Ty) := pad (write a)
def expose (c r : Bool) (a : Ty) (n : Nat) :=
  if r then n else max (fee c (shelf a + 8)) n

def charge (c : Bool) : {Γ : List Ty} → {m : E} → {a : Ty} → Check g Γ m a → Bool → Nat
  | _, _, a, .ret _, r => expose c r a (fee c (height a))
  | _, _, _, .lam (a := u) (b := a) t, r => expose c r (.arr u a) (max (fee c (height (.arr u a))) (charge c t false))
  | _, _, _, .zero, r => expose c r .ground (fee c 7)
  | _, _, _, .succ _, _ => fee c 23
  | _, _, b, .call (a := a) _ _, _ => fee c (height (.arr a b))
  | _, _, b, .bind (a := a) p q, _ =>
      max (fee c (max (height a + 6) (shelf b + 12)))
        (max (charge c p false) (charge c q false))
  | _, _, a, .recN _ _ _, _ => fee c (shelf a + 20)
  | _, _, _, .gen (j := j) (a := u) _ t, r => expose c r (.all j u) (max (fee c (height (.all j u))) (charge c t true))
  | _, _, _, .spec (j := j) (a := u) x _ _ t, r =>
      expose c r (inst j 0 x u) (max (extra c j (write x) (write u)) (charge c t true))

structure Measured (c : Bool) (d : Translated g Γ m a) (f : Bool → Nat) : Prop where
  code : keep c d.code = f false
  value : ∀ v, keep c (d.value v) = f true

variable (c : Bool)
theorem measureValue (v : IsValue m) (d : CBV g (Γ.map write) (raw m) (write a)) (n : Nat)
    (h : keep c d = n) :
    Measured c (fromValue (a := a) (Γ := Γ) v d) (fun r => expose c r a n) := by
  cases h
  constructor
  · cases m <;> first | contradiction | exact keepReturn c d
  · intro; rfl

theorem keepErase {Γ Δ : List Ty} {s} {a b : Ty}
    (e : CBV g Γ s a = CBV g Δ s b) (d : CBV g Δ s b)
    (ctx : Γ = Δ) (result : a = b) :
    keep c (Eq.mpr e d) = keep c d := by
  cases ctx; cases result; rfl

theorem measure (d : Check g Γ m a) : Measured c d.translate (charge c d) := by
  induction d with
  | ret e =>
    rw [Check.translate]
    simp only [charge]; apply measureValue
    exact keepVar c _
  | lam t ih =>
    rw [Check.translate]
    simp only [charge]; apply measureValue
    erw [keepLam,ih.code]
    rfl
  | zero =>
    rw [Check.translate]
    simp only [charge]; apply measureValue
    exact keepZero _ _
  | succ e =>
    rw [Check.translate]
    constructor
    · simp only [charge]
      erw [keepReturn,keepApp,keepSucc,keepVar]
      cases c <;> rfl
    · intro h; contradiction
  | call f x =>
    rw [Check.translate]
    constructor
    · simp only [charge]
      erw [keepApp,keepVar,keepVar]
      cases c
      · simp only [height,write,encode,wrk,fee,Bool.false_eq_true,ite_false,wtArr]
        omega
      · rfl
    · intro h; contradiction
  | bind p q l k =>
    rw [Check.translate]
    constructor
    · simp only [charge]
      erw [keepSeq,keepLam,l.code,k.code]
      cases c
      · simp only [height,shelf,wrk,fee,Bool.false_eq_true,ite_false,wtW]
        omega
      · simp [wrk,fee]
    · intro h; contradiction
  | recN z h n =>
    rw [Check.translate]
    constructor
    · simp only [charge]
      erw [keepApp,keepApp,keepApp,keepRec,keepVar,keepVar,keepVar]
      cases c
      · simp only [shelf,wrk,fee,Bool.false_eq_true,ite_false,wtStep,wtN,pad]
        omega
      · rfl
    · intro h; contradiction
  | gen v u ih =>
    rw [Check.translate]
    simp only [charge]; apply measureValue
    erw [keepGen,keepErase]
    · rw [ih.value]; rfl
    · exact bumpTy _ _
    · rfl
  | spec x jg v u ih =>
    rw [Check.translate]
    simp only [charge]; apply measureValue
    erw [keepErase]
    · erw [keepSpec,ih.value]
    · rfl
    · exact encodeInst _ _ _ _ _

end Aperture.Tier.Native.Ask
