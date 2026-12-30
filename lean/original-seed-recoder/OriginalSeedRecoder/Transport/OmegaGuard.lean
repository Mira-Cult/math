import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaBlank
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

theorem movingPad (q : moving h m r x y) (k : M) :
    moving (h ⊕ₚ k) m r x y := by
  have t := byMove (fun h m r x y t => moving (h ⊕ₚ F t) m r x y)
    ⟨mGoal (fun h m r x y t => movingN (h ⊕ₚ F t) m r x y) sym,
      by intro u;simp only [mGoal,mEval,moving,omega_quote]⟩
    (by intros;exact (movingRigid ..).mpr rfl)
    (by intro _ _ _ _ _ _ _ _ l;exact (movingTagged ..).mpr l)
    (by intro _ _ _ _ _ _ _ _ _ _ l f
        rw [addSucc,movingArrow]
        simp only [changeUp,fstPair] at l f;exact ⟨l,f⟩)
    (by intro _ _ _ _ _ _ _ l
        rw [addSucc,movingUni];simpa only [changeUp,fstPair] using l)
    q (pairN k Z)
  rwa [fstPair] at t

theorem movingGrow (q : moving h m r x y) (p : h ≤ₚ k) :
    moving k m r x y := by
  have t := movingPad q (k ⊖ₚ h)
  rwa [invSub _ _ p] at t

def guardMap (k z : M) :=
  run (Graded.Code.liftCode (constant 0) (.proj 0)) z (Exec.pin (S k) (S O))

declare_model_quote qGuardMap for guardMap [k, z]

theorem guardZ (k : M) : guardMap k Z = Exec.pin (S k) (S O) := runZ ..
theorem guardS (k z : M) : guardMap k (S z) = liftAt Z (guardMap k z) := by
  rw [guardMap,runS];unfold at1;rw [Exec.liftAtE,constE,Equations.proj];rfl

theorem guardBase (k c i : M) (p : i = Z → c = k) :
    linkAt Z c (guardMap k Z) i = S (later (S Z) i) := by
  rw [guardZ,Exec.pin,condS,predS]
  rcases casesZS i with rfl|⟨i,rfl⟩
  · rw [p rfl,pinHere,laterNow];rfl
  · rw [pinLater,laterBoth,laterZero,O,addS,addZ]

theorem guardLink (k z c i : M) (p : i = z → c = k) :
    linkAt Z c (guardMap k z) i = S (later (S z) i) := by
  have u := byDrop (fun z i l => (i = z → F l = G l) →
          linkAt Z (F l) (guardMap (G l) z) i = S (later (S z) i))
    ((Test.imp
      (show Test (M:=M) (fun u => F (G u) = F u) from
        ⟨BoolCode.test (F (G sym)) (F sym),by intro u;simp only [omega_quote,BoolCode.test_iff]⟩)
      (show Test (M:=M) (fun u => F (G (G u)) = G (G (G u))) from
        ⟨BoolCode.test (F (G (G sym))) (G (G (G sym))),by intro u;simp only [omega_quote,BoolCode.test_iff]⟩)).imp
      ⟨BoolCode.test (linkAt Z (F (G (G sym))) (guardMap (G (G (G sym))) (F sym)) (F (G sym)))
        (S (later (S (F sym)) (F (G sym)))),by intro u;simp only [later,omega_quote,BoolCode.test_iff]⟩)
    (by intro i e h;exact guardBase _ _ _ h)
    (by intro z e _;rw [guardS,underHere,laterNow];rfl)
    (by intro z i e ih h
        rw [guardS,laterBoth];exact underSuccess (ih fun l => h (congrArg S l)))
    z i (pairN c k)
  simp only [fstPair,sndPair] at u
  exact u p

theorem linkedGuard (k z c i : M) (p : i = z → c = k) (h : c = Z ∨ z ≠ Z) :
    linked (guardMap k z) Z c i (later (S z) i) := by
  suffices a : Exec.Linked (guardMap k z) Z c i (later (S z) i) from
    linkedIff.mpr ⟨a,a.flip⟩
  refine ⟨guardLink k z c i p,h.imp_right fun n => ?_⟩
  rw [←pos n,guardS,underHere]

#print axioms movingGrow
#print axioms linkedGuard
end Aperture.PRA.Finite.View
