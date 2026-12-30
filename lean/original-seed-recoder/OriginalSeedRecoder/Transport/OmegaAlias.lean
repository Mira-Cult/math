import OriginalSeedRecoder.Transport.OmegaSlots
import OriginalSeedRecoder.Arithmetic.PRAFlip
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

open Exec (linkAt liftAt pin small large)

theorem pinLater (z c i u : M) :
    linkAt Z c (liftAt u (Exec.shift z)) (S i) = S (S (i ⊕ₚ z)) := by
  simp only [linkAt,liftAt,Exec.shift,fstPair,sndPair,large (leSucc (leZ i)),condZ,addSucc]

theorem pinHere (z c : M) :
    linkAt Z c (liftAt (S c) (Exec.shift z)) Z = O := by
  simp only [linkAt,liftAt,Exec.shift,fstPair,sndPair,small (leR (S Z) : Z <ₚ S Z),
    getHere,condS,eqvHit _ _ rfl]
  rfl

theorem linkedPin (p : c = Z ∨ z ≠ Z) (i : M) :
    linked (pin c z) Z c (cond c i (S i)) (i ⊕ₚ z) := by
  suffices t : Exec.Linked (pin c z) Z c (cond c i (S i)) (i ⊕ₚ z) from
    linkedIff.mpr ⟨t,t.flip⟩
  rcases casesZS c with rfl|⟨c,rfl⟩
  · refine ⟨?_,Or.inl rfl⟩
    simp only [Exec.pin,condZ,linkAt,Exec.shift,fstPair,sndPair,large (leZ i)]
  · have e := p.resolve_left (Equations.nz _)
    rw [Exec.pin,condS,condS]
    refine ⟨?_,Or.inr ?_⟩
    · rw [pinLater,←addS,pos e]
    · rw [predS,pinHere]

theorem readAlias (s i : M) (b : machine.normal x) (h : machine.normal y) :
    read (args (alias s i x) y) (tagged s (cond s i (S i)) (args x y)) := by
  rw [alias,readArgs,opened,plugTagged,plugArgs,← opened,← opened,openedWk _ _ b,openedFresh h]

theorem hitAlias (k : c ≤ₚ v) (p : c = Z ∨ z ≠ Z) (i : M)
    (b : machine.normal x) (h : machine.normal y) :
    Span v d (hitWN v (S c)) z (atom c (point z (alias c i x)) y) (atom c (point (i ⊕ₚ z) x) y) := by
  simp only [atom,point,fstPair,sndPair,hitExact k]
  have f := pullIntro p (readAlias c i b h) ((movingTagged d _ _ _ _ _ _).mpr (linkedPin p i))
  have l := pullBound f
  exact ⟨l.1,l.2.1,fun _ _ => wireHit k f⟩

#print axioms linkedPin
#print axioms hitAlias
end Aperture.PRA.Finite.View
