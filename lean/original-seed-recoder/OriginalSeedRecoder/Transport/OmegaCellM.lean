import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaAlias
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

open BoolCode (both either both_iff either_iff test_iff le_iff)

def cellN (v w z s x y : M) :=
  let nv := BoolCode.test (changeAt (raising Z Z) (G y)) (G y)
  let direct := both (BoolCode.test w blankN)
    (both (BoolCode.test (F x) (later z (F y))) (BoolCode.test (G x) (G y)))
  let aliased := both (BoolCode.test w (hitWN v s)) (both (BoolCode.le (P s) v)
    (both (BoolCode.test (F x) z) (both (BoolCode.le z (F y))
      (both (BoolCode.test (G x) (alias (P s) (F y ⊖ₚ z) (G y))) nv))))
  cond s (both (BoolCode.test (G x) (G y)) nv) (either direct aliased)

def Cell (v w z s x y : M) := cellN v w z s x y = O

declare_model_quote qcellN for cellN [a, b, c, d, e, x] at v unfolding [cellN, raising, later]



theorem cellZero : Cell v w z Z x y ↔ G x = G y ∧ machine.normal (G y) := by
  simp only [Cell,cellN,condZ,both_iff,test_iff,chNormal]

theorem cellSucc : Cell v w z (S t) x y ↔
    (w = blankN ∧ F x = later z (F y) ∧ G x = G y) ∨
    (w = hitWN v (S t) ∧ t ≤ₚ v ∧ F x = z ∧ z ≤ₚ F y ∧
      G x = alias t (F y ⊖ₚ z) (G y) ∧ machine.normal (G y)) := by
  simp only [Cell,cellN,condS,predS,either_iff,both_iff,test_iff,le_iff,chNormal]

theorem blankCell (z s : M) (ny : machine.normal (G y)) :
    Cell v blankN z s (skip z s y) y := by
  rcases casesZS s with rfl|⟨s,rfl⟩
  · rw [cellZero,skipZ];exact ⟨rfl,ny⟩
  · apply cellSucc.mpr;left;simp only [skipS,point,fstPair,sndPair,and_self]

theorem aliasCell (k : s ≤ₚ v) (z i : M) (u : machine.normal x) :
    Cell v (hitWN v (S s)) z (S s) (point z (alias s i x)) (point (i ⊕ₚ z) x) := by
  apply cellSucc.mpr;right
  rw [point,point,fstPair,sndPair,fstPair,sndPair,cancelRight]
  exact ⟨rfl,k,rfl,leParts' ..,rfl,u⟩

theorem newCell (z s : M) : Cell v blankN (more s z) s fresh fresh := by
  have h := blankCell (v:=v) (more s z) s (y:=fresh) (by
    rw [fresh,point,sndPair];exact machine.normalVar _)
  rw [skipFresh] at h
  exact h

theorem Cell.under (h : Cell v w z s x y) (r : M) :
    Cell v w (more r z) s (over r x) (over r y) := by
  rcases casesZS s with rfl|⟨s,rfl⟩
  · obtain ⟨e,_⟩ := cellZero.mp h
    rw [cellZero]
    simp only [over,point,sndPair,e,true_and]
    exact machine.normalShift ..
  rw [cellSucc] at h ⊢
  rcases h with ⟨rfl,f,g⟩|⟨rfl,k,f,q,e,_⟩
  · left;rcases casesZS r with rfl|⟨r,rfl⟩ <;>
      simp only [over,point,fstPair,sndPair,more,condZ,condS,laterBoth,f,g,and_self]
  · right
    refine ⟨rfl,k,?_,?_,?_,?_⟩
    · rw [over,point,fstPair,f]
    · rcases casesZS r with rfl|⟨r,rfl⟩
      · rw [over,point,fstPair,more,more,condZ,condZ];exact q
      · rw [over,point,fstPair,more,more,condS,condS];exact leSucc q
    · rcases casesZS r with rfl|⟨r,rfl⟩ <;>
        simp only [over,point,fstPair,sndPair,more,condZ,condS,subSS,e,wkAlias]
    · rw [over,point,sndPair];exact machine.normalShift ..

theorem Cell.use (h : Cell v w z (S s) x y)
    (p : s = Z ∨ z ≠ Z) (k : machine.normal a) :
    Span v d w z (atom s x a) (atom s y a) := by
  rcases cellSucc.mp h with ⟨rfl,f,g⟩|⟨rfl,e,f,q,j,n⟩
  · have m : mobile z (atom s y a) := (mobileTagged ..).mpr p
    have u := Span.blank (v:=v) (d:=d) m
    simpa only [atom,ageTagged,f,g] using u
  · have u := hitAlias (d:=d) e p (F y ⊖ₚ z) n k
    rw [addComm,invSub _ _ q] at u
    simpa only [atom,point,fstPair,sndPair,f,j] using u

#print axioms Cell.under
#print axioms Cell.use
end Aperture.PRA.Finite.View
