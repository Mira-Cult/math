import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroNumProof
import OriginalSeedRecoder.Transport.SourceConnectBind
import OriginalSeedRecoder.Transport.PortEnter
import OriginalSeedRecoder.Transport.PortNumeric
import OriginalSeedRecoder.Transport.SourceStable
import OriginalSeedRecoder.Transport.ReviewTermTransport
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss less lessE eqvE small large leOrLt)
open BoolCode (both either)
open View (numeral num wkScope enter vNumeral nNumeral wkNumeral atNum)
variable {M : Type} [Ops M] [Model M]
open View (arr vArr hArr wkArr nArr hNumeral vAtNum hAtNum nAtNum wkAtNum)
variable {a b d v D g i j n x y z p q r t u w : M}

open View (quant hWk vWk vArrow)
variable {c f e A : M}

open View (interp depth neg qH hNeg hInterp hQuant wkInterp wkNeg)
open Checker (hasM substM pushM L R infer wfM)
variable {s l h : M}

/-! The local budget in the scanner is the larger of the principal
quantifier height and the child cost. The common reserve is enough
even for a negated family under the quantifier. -/
namespace Quantifier

def takeBind (s u : M) :=
  cond s (introA (numeral (variableN Z)) u) (introU u)

declare_model_quote qTakeBind for takeBind [s, u] at x

theorem takeT (ok : Clean g) (a0 : valid a) (k : qH s (height a) ≤ₚ d)
    (j : Proves nativeB v d (ghostB s D) (ctxB s g) u p a) :
    Proves nativeB v d D g (takeBind s u) (bindN p) (quant s a) := by
  rw [←hQuant] at k
  rcases Checker.peel s with rfl|⟨i,rfl⟩
  · rw [View.quantZero] at k
    rw [ghostB,ctxB,condZ,condZ] at j
    rw [takeBind,condZ,View.quantZero]
    exact j.bindA ok.1 (vNumeral _) a0 k
  · rw [View.quantSucc] at k
    rw [ghostB,ctxB,condS,condS] at j
    rw [takeBind,condS,View.quantSucc]
    exact j.bindU ok a0 k

theorem allTy (e s a : M) :
    interp e (Checker.bin 7 s a) = quant s (interp (enter e s) a) := by
  rw [Checker.bin,View.interpQuant (leR _),fstPair,sndPair,View.quantify,eqvHit _ _ rfl]

theorem exTy (e s a : M) :
    interp e (Checker.bin 8 s a) = neg (quant s (neg (interp (enter e s) a))) := by
  rw [Checker.bin,View.interpQuant (leLiteral (by decide)),fstPair,sndPair,View.quantify,
    eqvMiss _ _ (ltNe (Exec.ltLit (show 7 < 8 by decide))).symm]

theorem qLe (s a : M) : a ≤ₚ qH s a := by
  rcases Checker.peel s with rfl|⟨i,rfl⟩
  · rw [qH,condZ]
    exact leTrans (supLe.mp (leR _)).2 (leStep _)
  · rw [qH,condS];exact leStep _

theorem qSucc (s a : M) : qH s (S a) ≤ₚ S (qH s a) := by
  rcases Checker.peel s with rfl|⟨i,rfl⟩
  · rw [qH,condZ,qH,condZ]
    have a := supLe.mp (leR (supN (lit 3) a))
    exact leSucc (supLe.mpr ⟨leTrans a.1 (leStep _),leSucc a.2⟩)
  · rw [qH,condS,qH,condS];exact leR _

structure Room (s a p d : M) : Prop where
  cost : costN p ⊕ₚ lit 16 ≤ₚ d
  quant : qH s (depth a) ⊕ₚ lit 16 ≤ₚ d

theorem room (j : supN (qH s (F (descN a))) (costN p) ⊕ₚ lit 16 ≤ₚ d) :
    Room s a p d := by
  rw [descHeight] at j
  have h := supLe.mp (leR (supN (qH s (depth a)) (costN p)))
  exact ⟨leTrans (leAddRight h.2 _) j,leTrans (leAddRight h.1 _) j⟩

theorem Room.pay (u : Room s a p d) {i : Nat} (l : i ≤ 16) :
    depth a ⊕ₚ lit i ≤ₚ d :=
  leTrans (leAddLeft _ (leLiteral l)) (leTrans (leAddRight (qLe _ _) _) u.quant)

theorem Room.simple (u : Room s a p d) : qH s (depth a) ≤ₚ d :=
  leTrans (leParts ..) u.quant

theorem Room.further (u : Room s a p d) : S (S (qH s (depth a))) ≤ₚ d :=
  ByEquality.height2 u.quant

theorem Room.negated (u : Room s a p d) : qH s (S (depth a)) ≤ₚ d :=
  leTrans (qSucc ..) (leTrans (leStep _) u.further)

theorem Room.number (u : Room s a p d) : lit 6 ≤ₚ d := leTrans (leParts' ..) (u.pay (by decide))

theorem Room.afterSub (u : Room s a p d) (w : M) :
    depth (substM s Z w a) ⊕ₚ lit 2 ≤ₚ d := by
  rw [View.depthSub];exact u.pay (by decide)

end Quantifier

#print axioms Quantifier.takeT
#print axioms Quantifier.Room.negated
end Aperture.PRA.Finite.Expr.Plain
