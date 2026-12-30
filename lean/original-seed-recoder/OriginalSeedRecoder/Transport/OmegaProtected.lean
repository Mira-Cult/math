import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaGuard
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

open Rows (width)
variable {e p j : M}

open Exec (liftAt linkAt)
variable {h m k : M}

def protectedN (k z a : M) := movingN (height a) (guardMap k z) Z a (ageShift (S z) a)
def Protected (k z a : M) := protectedN k z a = O
declare_model_quote qprotectedN for protectedN [a, b, c] at v



theorem Protected.move (h : Protected k z a) (b : height a ≤ₚ d) :
    moving d (guardMap k z) Z a (ageShift (S z) a) := movingGrow h b

theorem Protected.weak (h : Protected k z a) : Protected k z (wk a) := by
  have t := h.move (leR _)
  have w := (movingBound t).1
  have g := movingChange t (raising Z O)
  rw [(changeLaws ((mobileSucc ..).2 w) _).2.2,chRaise] at g
  unfold Protected protectedN
  rw [hWk w];exact g

theorem Protected.rigid (a : M) : Protected k z (Expr.rigid a) := by
  unfold Protected protectedN;rw [ageRigid]
  exact (movingRigid ..).mpr rfl

theorem Protected.dep (p : Protected k z a) (q : Protected k z b) :
    Protected k z (arrow a b) := by
  unfold Protected protectedN
  rw [heightArrow,ageArrow]
  have h := supLe.mp (leR (supN (height a) (height b)))
  exact (movingArrow ..).mpr ⟨p.move h.1,q.move h.2⟩

theorem Protected.arr (p : Protected k z a) (q : Protected k z b) :
    Protected k z (View.arr a b) := p.weak.dep q.weak

theorem Protected.uni (p : Protected k (S z) a) : Protected k z (Expr.uni a) := by
  unfold Protected protectedN
  rw [heightUni,ageUni]
  apply (movingUni ..).mpr
  rw [← guardS];exact p

theorem Protected.tag (i : M) (p : i = z → c = k) (q : c = Z ∨ z ≠ Z) (a : M) :
    Protected k z (tagged c i a) := by
  unfold Protected protectedN
  rw [ageTagged];exact (movingTagged ..).mpr (linkedGuard _ _ _ _ p q)

theorem Protected.neg (p : Protected k z a) : Protected k z (View.neg a) :=
  p.arr (Protected.rigid _)
theorem Protected.dbl (p : Protected k z a) : Protected k z (double a) := p.neg.neg
theorem Protected.conj (p : Protected k z a) (q : Protected k z b) :
    Protected k z (View.conj a b) := (p.arr q.neg).neg
theorem Protected.disj (p : Protected k z a) (q : Protected k z b) :
    Protected k z (View.disj a b) := p.neg.arr q.dbl
theorem Protected.iffW (p : Protected k z a) (q : Protected k z b) :
    Protected k z (equiv a b) := (p.arr q).conj (q.arr p)
theorem Protected.atNum (x i : M) : Protected k (S z) (View.atNum x i) :=
  Protected.tag Z (fun h => False.elim (Equations.nz _ h.symm)) (.inl rfl) _
theorem Protected.number (i : M) : Protected k z (numeral i) :=
  (((Protected.atNum ..).dep (Protected.atNum ..)).arr
    ((Protected.atNum ..).arr (Protected.atNum ..))).uni

theorem Protected.quant (p : Protected k (more s z) a) : Protected k z (View.quant s a) := by
  rcases casesZS s with rfl|⟨s,rfl⟩
  · rw [moreZero] at p;rw [quantZero];exact (Protected.number _).dep p
  · rw [moreSucc] at p;rw [quantSucc];exact p.uni

#print axioms Protected.move
#print axioms Protected.quant
#print axioms Protected.tag
end Aperture.PRA.Finite.View
