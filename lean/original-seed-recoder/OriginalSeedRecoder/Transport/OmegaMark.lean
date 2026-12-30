import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaWireMem
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Aperture.PRA.Finite.Printer (arrN blankN hitN boxN cardHeight maximumN maxLeft maxRight)
open Aperture.PRA.Finite.Expr.Plain (nativeB Wired hitWN)
local notation "printW" => Aperture.PRA.Finite.Printer.cardN
variable {v d w u z a b x y c i s t r f : M}
open Aperture.PRA.Finite.Expr.Plain (noWire dblWN andWN orWN bothWN quantWN memberWN equalWN)

open Aperture.PRA.Finite.Expr.Plain (basisN rootMN rootBN expandN specWireN unboxWireN markN)
open Aperture.Graded.PrimitiveDescent.Walk (grow)

open Checker (termSub termLift underM liftM substM pushM wfM)
open Exec (ltLit small large eqvE)
open Aperture.PRA.Finite.Printer (readN readLeaf readNeg readPair readQuant closeD shiftD)
open Aperture.Graded.PrimitiveDescent.Walk (marking chosen occ incAt)

def chosenAt (s i x : M) :=
  cond (F x) Z (eqv s (F x) (eqv i (G x) O Z) Z)
def occN (v s i x : M) := cond (chosenAt s i x) blankN (hitWN v s)

def wireLeaf (t s x y : M) := eqv t O (equalWN s x y) (memberWN s x y)
def wireConn (t x y : M) := eqv t (lit 4) (arrN x y) (eqv t (lit 5) (andWN x y) (orWN x y))
def wireQuant (t s x : M) := eqv t (lit 7) (quantWN s x) (noWire (quantWN s (noWire x)))

declare_model_quote qchosenAt for chosenAt [a, b, c] at v


declare_model_quote qoccN for occN [a, b, c, d] at v



@[pra_eval] theorem occModel (v s i x : E) (m : Fin 1 → M) :
    eval (occ v s i x) m = occN (eval v m) (eval s m) (eval i m) (eval x m) := by
  simp only [occ,chosen,occN,chosenAt,eqvE,pra_eval];rfl

theorem markBot (v s i a : M) :
    markN v s i (pairN Z a) = blankN := by
  rw [markN,readLeaf _ (t:=Z) (ltLit (show 0 < 3 by decide))]
  simp only [at1,marking,pra_eval,eqvE,show (lit 0:M) = Z from rfl,eqvHit _ _ rfl]

theorem markAtom (h : t <ₚ lit 3) (n : t ≠ Z) (v s i u x y : M) :
    markN v s i (pairN t (pairN u (pairN x y))) =
      wireLeaf t u (occN v s i x) (occN v s i y) := by
  rw [markN,readLeaf _ h]
  simp only [at1,marking,pra_eval,eqvE,show (lit 0:M) = Z from rfl,eqvMiss _ _ n];rfl

theorem markingClose (t x y : M) : closeD marking t x y =
    eqv t (lit 3) (noWire y) (eqv t (lit 4) (arrN x y) (eqv t (lit 5) (andWN x y)
      (eqv t (lit 6) (orWN x y) (wireQuant t x y)))) := by
  simp only [closeD,at1,marking,pra_eval,eqvE];rfl

theorem markNeg (v s i x : M) :
    markN v s i (pairN (lit 3) x) = noWire (markN v s i x) := by
  rw [markN,readNeg,markingClose,eqvHit _ _ rfl];rfl

theorem threeTags (p : lit 3 <ₚ t) (q : t <ₚ lit 7) :
    t = lit 4 ∨ t = lit 5 ∨ t = lit 6 := by
  have p' : lit 4 ≤ₚ t := p
  have q' : t ≤ₚ lit 6 := lePred q
  rcases ltOrEq p' with u|u
  · have r : lit 5 ≤ₚ t := u
    rcases ltOrEq r with h|h
    · exact .inr (.inr ((ltOrEq q').resolve_left fun j => notLT _ (leTrans j h)))
    · exact .inr (.inl h.symm)
  · exact .inl u.symm

theorem markPair (lo : lit 3 <ₚ t) (hi : t <ₚ lit 7) (v s i x y : M) :
    markN v s i (pairN t (pairN x y)) = wireConn t (markN v s i x) (markN v s i y) := by
  rw [markN,readPair _ lo hi,fstPair,sndPair,markingClose,eqvMiss _ _ (ltNe lo).symm]
  unfold wireConn markN
  rcases threeTags lo hi with rfl|rfl|rfl <;> simp only [Exec.eqvLit] <;> rfl

theorem markShift (v s i t : M) :
    shiftD marking t (pairN v (pairN s i)) = pairN v (pairN s (underM s i t)) := by
  simp only [shiftD,at1,marking,incAt,pra_eval,eqvE];rfl

theorem markQuant (m : lit 7 ≤ₚ t) (v s i u x : M) :
    markN v s i (pairN t (pairN u x)) =
      wireQuant t u (markN v s (underM s i u) x) := by
  have a : t ≠ lit 3 := (ltNe (leTrans (ltLit (show 3 < 7 by decide)) m)).symm
  have b : t ≠ lit 4 := (ltNe (leTrans (ltLit (show 4 < 7 by decide)) m)).symm
  have c : t ≠ lit 5 := (ltNe (leTrans (ltLit (show 5 < 7 by decide)) m)).symm
  have d : t ≠ lit 6 := (ltNe (leTrans (ltLit (show 6 < 7 by decide)) m)).symm
  rw [markN,readQuant _ m,fstPair,sndPair,markShift,markingClose,eqvMiss _ _ a,
      eqvMiss _ _ b,eqvMiss _ _ c,eqvMiss _ _ d];rfl

#print axioms markAtom
#print axioms markPair
#print axioms markQuant
end Aperture.PRA.Finite.View
