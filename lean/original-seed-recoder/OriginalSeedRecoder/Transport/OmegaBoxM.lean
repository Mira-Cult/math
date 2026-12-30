import OriginalSeedRecoder.Transport.OmegaSupportM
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

theorem readWitness (h : Normal e) (s a : M) (p : machine.normal x) :
    read (args (witness s a e) x) (interp (push e s x) a) := by
  rw [witness,readArgs,openInterp h p]

theorem hitNumber (h : Normal e) (p : machine.normal x) :
    Span v d (hitWN v O) Z (atNum (witness Z a e) x) (interp (push e Z x) a) := by
  exact ⟨(mobileTagged ..).mpr (.inl rfl),vInterp ..,
    fun _ u => hitZero v (readWitness h _ _ p) (vInterp ..) u⟩

theorem hitPositive (h : Normal e) (p : machine.normal x)
    (k : S s ≤ₚ v) (t : wfM c a ≠ Z) :
    Span v d (hitWN v (S (S s))) (S O)
      (tagged (S s) (S O) (args (witness (S s) a e) x))
      (ageShift O (interp (push e (S s) x) a)) := by
  rw [hitExact k]
  refine ⟨(mobileTagged ..).mpr (.inr (Equations.nz _)),Plain.ageMobile (vInterp ..) _,?_⟩
  intro _ u
  rw [heightAge (vInterp ..)] at u
  apply wireHit k
  apply pullIntro (Or.inr (Equations.nz _)) (readWitness h _ _ p)
  have f := (support s x e t).move u
  rw [guardZ] at f;exact f

theorem overCell (x s : M) :
    Cell v blankN (S O) (S s) (over (S s) (pt x)) (over (S s) (pt x)) := by
  apply cellSucc.mpr;left
  refine ⟨rfl,?_,rfl⟩
  rw [over,point,fstPair,pt,point,fstPair,moreSucc,laterBoth,O,laterNow]

theorem boxWire (k : S s ≤ₚ v) (w : wfM c a ≠ Z) (e x : M) :
    Span v d (memberWN (S s) blankN (hitWN v (S (S s)))) O
      (mem (S s) (pt x) (older (pt (witness (S s) a e)))) (scopeBox s e a x) := by
  rw [memberSucc,memSucc,scopeBox,inside,← equalSucc]
  apply Span.box
  apply Span.arr
  · have y := newCell (v:=v) O (S s)
    rw [moreSucc] at y
    exact wireEqual (overCell _ _) y
  · apply Span.dbl
    simp only [atom,over,older,pt,point,fstPair,sndPair,moreSucc,wkWitness]
    exact hitPositive (normalScope ..) (machine.normalVar _) k w

#print axioms hitPositive
#print axioms boxWire
end Aperture.PRA.Finite.View
