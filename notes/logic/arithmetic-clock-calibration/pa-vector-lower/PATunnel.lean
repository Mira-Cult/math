import PAWires
/-! Eliminate the three equality aliases at an arithmetic port by an
actual Hilbert certificate. No arithmetic truth assumption is used. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib

namespace Remap
open Ordinary

def takeSecond {p q : Form} {G : List Form} (h : At G (.and p q)) : At G q :=
  let f := newest (.neg q) G
  Ordinary.counter q (packed p (weak p f)) (weak _ h)

def openAlias {p q : Form} (j : Nat) (n : j ∉ q.freeVars)
    (s : Cert (.imp p q)) : Cert (.imp (.ex j p) q) :=
  let G := [Form.ex j p]
  let K := .neg q::G
  let a : At K (.neg p) := oppose p (give K s) (newest _ G)
  let b : At K (.all j (.neg p)) := introAll j
    ⟨n,by simp [Form.ex,Form.freeVars],trivial⟩ a
  packed _ (Ordinary.counter q b (weak _ (newest _ [])))

def useAlias {j : Nat} {x y : Term} {G : List Form} {f : Form}
    (u : SafeSubst j x f) (w : SafeSubst j y f)
    (a : At G (.eq x y)) (b : At G (f.subst j x)) : At G (f.subst j y) :=
  app (app (give _ (.eqSubst _ _ _ _ u w)) a) b

variable {k : Nat} {p : PA.Form}
abbrev route (k y x : Nat) (p : PA.Form) := lift (expr (wire k y x) p)

def clearedPath (u : above 2 p) (l : 66 < k) :
    Cert (.imp (.and (.eq (V 64) (V 21))
      (.and (.eq (V 65) (V (k+1))) (.and (.eq (V 66) .zero) (route k 64 65 p))))
      (route k 21 (k+1) p)) := by
  let P := Form.and (.eq (V 64) (V 21))
      (.and (.eq (V 65) (V (k+1))) (.and (.eq (V 66) .zero) (route k 64 65 p)))
  have a : At [P] P := newest _ []
  have r : At [P] (route k 64 65 p) := takeSecond (takeSecond (takeSecond a))
  have b : At [P] ((route k 64 65 p).subst 64 (V 64)) := by
    simpa only [route,replaceWire 64 65 u 64 (show 64<k+2 by omega),
      ↓reduceIte,show (65:Nat)≠64 by decide] using r
  have d := useAlias (safeWire 64 65 u 64 (show 64 < k+2 by omega))
    (safeWire 64 65 u 64 (show 21 < k+2 by omega)) (first a) b
  have c : At [P] ((route k 21 65 p).subst 65 (V 65)) := by
    simpa only [route,replaceWire 64 65 u 21 (show 64<k+2 by omega),
      replaceWire 21 65 u 65 (show 65<k+2 by omega),↓reduceIte,show (65:Nat)≠64 by decide,show (21:Nat)≠65 by decide] using d
  have t := useAlias (safeWire 21 65 u 65 (show 65 < k+2 by omega))
    (safeWire 21 65 u 65 (show k+1 < k+2 by omega)) (first (takeSecond a)) c
  rw [replaceWire 21 65 u (k+1) (show 65<k+2 by omega)] at t
  exact t

theorem freeRoute (h : Clean p) (l : 66 < k) (i : Nat)
    (a : i ∈ (route k 21 (k+1) p).freeVars) : i < 64 ∨ 66 < i := by
  rw [route,lift_free] at a
  have v := cleanUnder _ _ h _ a
  change i=21 ∨ i=k+1 at v
  omega

def tunnel (u : above 2 p) (h : Clean p) (l : 66 < k) :
    Cert (.imp (lift (Port (V 21) (V (k+1)) .zero (peg k p)))
      (route k 21 (k+1) p)) := by
  have v := freeRoute h l
  have a := openAlias 66 (fun b => by have := v _ b; omega) (clearedPath u l)
  have b := openAlias 65 (fun s => by have := v _ s; omega) a
  exact openAlias 64 (fun s => by have := v _ s; omega) b

end Remap
end PALogic.Spec.PA.Unary.Fib
