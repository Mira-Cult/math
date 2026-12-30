import OriginalSeedRecoder.Transport.SourceQuote
import OriginalSeedRecoder.Transport.ZeroBody

/-! Static check before ticket decoration. Row payloads now carry
    unpadded subprograms. A seal is checked once, at the global width,
    against both grade and arithmetic action. The test cannot bypass
    a missing subderivation via an untyped "absurd" row. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select)
variable {M : Type} [Ops M] [Model M]

open BoolCode (both either lt)

structure Backend where
  k : Channels
  w : PR 1

def wiredN (B : Backend) (v d r a t : M) :=
  either (lt d (F r)) (both (B.k.wrN d (cardN d r) Z Z a t)
    (at1 B.w (pairN v (cardN d r))))
def Wired (B : Backend) (v d r a t : M) :=
  F r ≤ₚ d → B.k.Wires d (cardN d r) Z Z a t ∧ WireOK B.w v (cardN d r)

theorem wiredIff (B : Backend) (v d r a t : M) :
    wiredN B v d r a t = O ↔ Wired B v d r a t := by
  rw [wiredN,BoolCode.either_iff,BoolCode.both_iff,BoolCode.lt_iff,Wired]
  constructor
  · rintro (j|j) h
    · exact (notLT d (leTrans j h)).elim
    · exact j
  · intro e
    rcases Exec.leOrLt (F r) d with h|h
    · exact .inr (e h)
    · exact .inl h

@[omega_quote] theorem qWire (B : Backend) (v d r a t : PR 1) (u : M) :
    at1 (wiredN B v d r a t) u =
    wiredN B (at1 v u) (at1 d u) (at1 r u) (at1 a u) (at1 t u) := by
  simp only [wiredN,omega_quote]

def gate (B : Backend) (v d D g p t k a b i q r l z : M) :=
  (either (both (BoolCode.test k (lit 0)) (both (BoolCode.test p (varN i)) (atSlot i g t)))
  (either (both (BoolCode.test k (lit 1)) (both l (both (BoolCode.test p (bindN q)) (both (BoolCode.test t (arrow a b)) (both (neatN g) (both (mobileN O a) (both (mobileN O b) (both (lt (height a) d) (lt (height b) d)))))))))
  (either (both (BoolCode.test k (lit 2)) (both l (both (BoolCode.test p (bindN q)) (both (BoolCode.test t (uni a)) (both (neatN g) (both (movableN g) (both (mobileN O a) (lt (height a) d))))))))
  (either (both (BoolCode.test k (lit 3)) (both l (both z (both (BoolCode.test p (feedN q r)) (both (BoolCode.test t (opened b i)) (numericN D i))))))
  (either (both (BoolCode.test k (lit 4)) (both l (both (BoolCode.test p (sealN q r)) (both (normalN i) (wiredN B v d r (opened a i) t)))))
  (either (both (BoolCode.test k (lit 5)) (both l (both (BoolCode.test p (replayN q)) (both (normalN i) (B.k.mvN d (Exec.gapAt O) O (opened a i) t)))))
  (both (BoolCode.test k (lit 6)) (both l (castN D g a t i)))))))))

def Cases (B : Backend) (v d D g p t k a b i q r : M) (L R : Prop) :=
  (k = lit 0 ∧ p = varN i ∧ At i g t) ∨
  (k = lit 1 ∧ L ∧ p = bindN q ∧ t = arrow a b ∧ Neat g ∧ valid a ∧ valid b ∧ height a <ₚ d ∧ height b <ₚ d) ∨
  (k = lit 2 ∧ L ∧ p = bindN q ∧ t = uni a ∧ Neat g ∧ Movable g ∧ valid a ∧ height a <ₚ d) ∨
  (k = lit 3 ∧ L ∧ R ∧ p = feedN q r ∧ t = opened b i ∧ Numeric D i) ∨
  (k = lit 4 ∧ L ∧ p = sealN q r ∧ machine.normal i ∧ Wired B v d r (opened a i) t) ∨
  (k = lit 5 ∧ L ∧ p = replayN q ∧ machine.normal i ∧ B.k.Moves d (Exec.gapAt O) O (opened a i) t) ∨
  (k = lit 6 ∧ L ∧ Cast D g a t i)

theorem gateIff (B : Backend) (v d D g p t k a b i q r l z : M) :
    gate B v d D g p t k a b i q r l z = O ↔ Cases B v d D g p t k a b i q r (l = O) (z = O) := by
  simp only [gate,Cases,BoolCode.both_iff,BoolCode.either_iff,BoolCode.test_iff,
    BoolCode.lt_iff,atSlot_iff,neatN_iff,valid,mobile,Movable,numericN_iff,
    normalN_iff,Channels.Moves,wiredIff,castN_iff]

@[omega_quote] theorem qGate (B : Backend) (v d D g p t k a b i q r l z : PR 1) (u : M) :
    at1 (gate B v d D g p t k a b i q r l z) u =
      gate B (at1 v u) (at1 d u) (at1 D u) (at1 g u) (at1 p u) (at1 t u)
        (at1 k u) (at1 a u) (at1 b u) (at1 i u) (at1 q u) (at1 r u) (at1 l u) (at1 z u) := by
  simp only [gate,omega_quote]

#print axioms gateIff
end Aperture.PRA.Finite.Expr.Plain
