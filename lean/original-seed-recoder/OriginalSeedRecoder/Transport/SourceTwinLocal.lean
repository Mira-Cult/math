import OriginalSeedRecoder.Transport.SourceTwinSteps
import OriginalSeedRecoder.Transport.SourceLeaves

/-! Ghost invariance uses observable data of each operand. In the binary
    case the right parameter is computed from the common left return;
    it is not a second independent lookup. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

namespace Relay
open View (arr neg double conj disj quant equal interp tm lookup wkScope Normal depth)
open Checker (bin substM underM)
open Exec (ltLit less large small)


open JourneyLaw

structure Transparent (M : Type) [Ops M] where
  first : ∀ (k : Nat) (a : M) {p q : M}, Co p q →
    Co (restore (grab k a) p) (restore (grab k a) q)
  next : ∀ (k : Nat) (a l : M) {p q : M}, Co p q →
    Co (restore (hand k a l) p) (restore (hand k a l) q)
  last : ∀ (k : Nat) (a l j : M) {p q : M}, Co p q →
    restore (splice k a l j) p = restore (splice k a l j) q

variable (op : Transparent M) {t p q a : M} {k : Nat}

theorem twinLeaf (lo : t <ₚ lit 3) (m : Arm t k) :
    twin leafTable (pairN t a) p q := by
  intro h
  rw [leafJ _ lo,leafJ _ lo,atomAt _ m,atomAt _ m,sameLeaf _ _ h]

include op

theorem twinNeg (ih : BothSub leafTable (pairN (lit 3) a) p q) :
    twin leafTable (pairN (lit 3) a) p q := by
  intro h
  have eq := ih .neg (by simp only [twins,call,sndPair,stage,duo,fstPair];exact Checker.smaller (leR _))
  simp only [twins,call,sndPair,stage,duoRead,fstPair] at eq
  have s : Arm (lit 3:M) 3 := low (by decide)
  have e := eq (op.first 3 a h)
  simp only [negJ,firstAt _ s,singleAt _ s,e]
  exact op.last _ _ _ _ h

theorem twinBinary (lo : lit 3 <ₚ t) (hi : t <ₚ lit 7) (m : Arm t k)
    (left : twin leafTable (F a) (restore (grab k a) p) (restore (grab k a) q))
    (right : twin leafTable (G a)
      (restore (hand k a (runJ (engine leafTable) (F a) (restore (grab k a) p))) p)
      (restore (hand k a (runJ (engine leafTable) (F a) (restore (grab k a) q))) q)) :
    twin leafTable (pairN t a) p q := by
  intro h
  have e := left (op.first k a h)
  rw [e] at right
  have u := right (op.next k a _ h)
  simp only [pairAt _ m _ _ lo hi,e,u]
  exact op.last _ _ _ _ h

theorem twinBinder (lo : lit 7 ≤ₚ t) (m : Arm t k)
    (child : twin leafTable (G a) (restore (grab k a) p) (restore (grab k a) q)) :
    twin leafTable (pairN t a) p q := by
  intro h
  have e := child (op.first k a h)
  simp only [quantAt _ m _ _ lo,e]
  exact op.last _ _ _ _ h

#print axioms twinBinary
end Relay
end Aperture.PRA.Finite.Expr.Plain
