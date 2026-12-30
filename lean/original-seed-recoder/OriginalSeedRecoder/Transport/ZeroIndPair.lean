import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroNumProof
import OriginalSeedRecoder.Transport.OmegaPacket
import OriginalSeedRecoder.Transport.OmegaCardShift
import OriginalSeedRecoder.Transport.OmegaNumForm
import OriginalSeedRecoder.Transport.ReviewSchemas
import OriginalSeedRecoder.Transport.SourceGood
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

/-! The induction iterator carries a Church pair. Both components are
shared, then shifted once when its continuation is abstracted. -/

def openPack (v a b c w : M) :=
  insertAt (resume a b c) (name (wk c)) (prodWireN v) w

theorem pkgOpenT (u : Good a) (l : Good b) (m : Good c)
    (k : height (resume a b c) ≤ₚ d)
    (p : Proves nativeB v d D g w x (pkg a b)) :
    Proves nativeB v d D g (openPack v a b c w) (sealN x (prodWireN v)) (resume a b c) := by
  have n := normalName m.weaker.1
  have h := pkgWire v u l m.1 m.validity k
  rw [← openPair u l n] at h
  exact p.wire n h

def resumeAt (a b c : M) :=
  lamAt (arr a (arr b c)) (appAt (appAt
    (digitPort Z (wk (arr a (arr b c)))) (digitPort (lit 2) (wk a))) (digitPort O (wk b)))

theorem resumeT (ok : Clean g) (u : Good a) (l : Good b) (m : Good c)
    (k : height (resume a b c) ≤ₚ d) (x : At O g a) (y : At Z g b) :
    Proves nativeB v d D g (resumeAt a b c)
      (bindN (feedN (feedN (varN Z) (varN (lit 2))) (varN O))) (resume a b c) := by
  let t := wk (arr a (arr b c))
  have h := portT (v:=v) (d:=d) (D:=consN O D) (slotHere (weak g) t)
  have e : t = arr (wk a) (arr (wk b) (wk c)) := by unfold t; rw [wkArr,wkArr]
  have f : Proves nativeB v d (consN O D) (consN t (weak g)) (digitPort Z t) (varN Z)
      (arr (wk a) (arr (wk b) (wk c))) := by rw [← e];exact h
  have j := f.app (portT (slotNext x t)) u.weaker.1 (l.weaker.arr m.weaker).1
  exact (j.app (portT (slotNext y t)) l.weaker.1 m.weaker.1).lam ok.1
    (u.arr (l.arr m)).validity m.validity k

def packBind (a b : M) :=
  introU (resumeAt (ageShift Z (wk a)) (ageShift Z (wk b)) (unitTag (variableN Z)))

theorem unitGood : Good (unitTag (variableN Z) : M) := by
  exact ⟨nAtNum (numFresh Z).normal (numLit Z Z).normal, by
    rw [unitTag,View.atNum,mobileTagged];exact Or.inl rfl⟩

theorem pkgBindT (ok : Clean g) (u : Good a) (l : Good b)
    (k : height (pkg a b) ≤ₚ d) (x : At O g a) (y : At Z g b) :
    Proves nativeB v d D g (packBind a b)
      (bindN (bindN (feedN (feedN (varN Z) (varN (lit 2))) (varN O)))) (pkg a b) := by
  have h := k
  rw [pkg,heightUni] at h
  exact (resumeT ok.weaker.raised u.weaker.raised l.weaker.raised unitGood
    (leTrans (leStep _) h) (inLift (inWeak x)) (inLift (inWeak y))).bindU ok
      (vResume u.weaker.raised.validity l.weaker.raised.validity (vUnit _)) k

def makePack (a b x y : M) :=
  appAt (lamAt a (appAt (lamAt (wk b) (packBind (wk (wk a)) (wk (wk b)))) y)) x

theorem pkgMakeT (ok : Clean g) (u : Good a) (l : Good b)
    (k : height (pkg a b) <ₚ d) (x : Proves nativeB v d D g t p a)
    (y : Proves nativeB v d (consN O D) (consN (wk a) (weak g)) w q (wk b)) :
    Proves nativeB v d D g (makePack a b t w) (packetN p q) (pkg a b) := by
  have n := goodPkg u l
  have base := (supLe.mp (leR (supN (height a) (S (height b)))))
  have bound : height a ≤ₚ height (pkg a b) ∧ height b ≤ₚ height (pkg a b) := by
    rw [hPkg u.validity l.validity]
    have h := leTrans (leStep (supN (height a) (S (height b)))) (leTrans (leStep _) (leStep _))
    exact ⟨leTrans base.1 h,leTrans (leStep _) (leTrans base.2 h)⟩
  have m := goodPkg u.weaker l.weaker
  have e := wkPkg u.2 l.2
  have h₁ : height (pkg (wk a) (wk b)) = height (pkg a b) := by
    rw [← e,hWk n.validity]
  have e' := wkPkg u.weaker.2 l.weaker.2
  have h₂ : height (pkg (wk (wk a)) (wk (wk b))) ≤ₚ d := by
    rw [← e',hWk m.validity,h₁];exact leTrans (leStep _) k
  have ok' := ok.next u.weaker
  have ok'' := ok'.next l.weaker.weaker
  have ha : height (arr a (pkg a b)) ≤ₚ d := by
    rw [hArr u.validity n.validity,View.supRight bound.1];exact k
  have hb : height (arr (wk b) (pkg (wk a) (wk b))) ≤ₚ d := by
    rw [hArr l.weaker.validity m.validity,hWk l.validity,h₁,View.supRight bound.2];exact k
  unfold makePack packetN
  refine Proves.app (Proves.lam ?_ ok.1 u.validity n.validity ha) x u.1 n.1
  rw [e]
  refine Proves.app (Proves.lam ?_ ok'.1 l.weaker.validity m.validity hb) y l.weaker.1 m.1
  rw [e']
  exact pkgBindT ok'' u.weaker.weaker l.weaker.weaker h₂
    (slotNext (slotHere _ _) _) (slotHere _ _)

declare_model_quote qZopenPack for openPack [a, b, c, d, e]

declare_model_quote qZresumeAt for resumeAt [a, b, c]

declare_model_quote qZpackBind for packBind [a, b]

declare_model_quote qZmakePack for makePack [a, b, c, d]

#print axioms pkgOpenT
#print axioms pkgMakeT
end Aperture.PRA.Finite.Expr.Plain
