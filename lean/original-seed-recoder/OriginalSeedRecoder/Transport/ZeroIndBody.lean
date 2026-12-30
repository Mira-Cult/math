import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroIndStep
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

/-! The base and successor are two finite packets. The numeral
program calls the step on its stored proof-counter pair. -/

def indBase (a : M) :=
  makePack (numeral (number Z)) (opened a (number Z)) zPack
    (digitPort (lit 3) (wk (opened a (number Z))))
def indAt (v a i : M) :=
  let x := instPack v (chunk a) i (digitPort Z (numeral i)) (stepProg v a) (indBase a)
  let b := opened a i
  appAt (openPack v (numeral i) b b x) (lamAt (numeral i) (selfAt (wk b)))

def indAtCode (v : M) :=
  let iter := feedN (feedN (sealN (varN Z) (natWireN v)) (stepCode v)) (packetN zeroN (varN (lit 3)))
  feedN (sealN iter (prodWireN v)) (bindN ident)

theorem indBaseT (ok : Clean g) (u : Good a) (ka : Nine (height a) d)
    (h : At (lit 2) g (opened a (number Z))) :
    Proves nativeB v d D g (indBase a) (packetN zeroN (varN (lit 3)))
      (opened (chunk a) (number Z)) := by
  have lo := nineBase ka
  rw [openChunk u (machine.normalNum Z)]
  refine pkgMakeT ok (goodNumber (machine.normalNum Z)) (u.plug _) ?_
    (zProves ok (smallArg (k:=9) (by decide) lo)) (portT (slotNext h _))
  rw [hPkg (vNumeral _) (vOpened u.validity _),hNumeral,hOpened u.validity]
  change S (S (S (S (supN (lit 3) (S (height a)))))) ≤ₚ d
  indBudget

theorem indAtT (ok : Clean g) (u : Good a) (ka : Nine (height a) d)
    (h : At (lit 2) g (opened a (number Z))) (s : At O g (hyp a))
    (m : Numeric D i) (x : At Z g (numeral i)) :
    Proves nativeB v d D g (indAt v a i) (indAtCode v) (opened a i) := by
  have lo := nineBase ka
  have k : S (S (height (chunk a))) ≤ₚ d := by rw [hChunk u.validity];indBudget
  have t := iterT (v:=v) (D:=D) u.chunk.1 u.chunk.validity k m.normal (portT x)
    (stepProgT ok u ka s) (indBaseT ok u ka h)
  rw [openChunk u m.normal] at t
  have z := u.plug i
  have w := goodNumber m.normal
  have bnd : height (resume (numeral i) (opened a i) (opened a i)) ≤ₚ d := by
    rw [hResume w.validity z.validity z.validity,hNumeral,supEq,hOpened u.validity]
    indBudget
  have b : height (arr (numeral i) (arr (opened a i) (opened a i))) ≤ₚ d := by
    rw [hArr w.validity (z.arr z).validity,hArr z.validity z.validity,hNumeral,supEq,hOpened u.validity]
    indBudget
  refine (pkgOpenT w z z bnd t).app ?_ (w.arr (z.arr z)).1 z.1
  refine Proves.lam ?_ ok.1 w.validity (z.arr z).validity b
  rw [wkArr]
  refine selfT (cleanWeak ..) z.weaker.validity ?_
  rw [hWk z.validity,hOpened u.validity]
  change S (height a) ≤ₚ d
  iterate 8 apply leTrans (leStep _)
  exact ka

def indPack (v a : M) :=
  lamAt (opened a (number Z)) (lamAt (hyp (under a))
    (introA (numeral (variableN Z)) (indAt v (under (under (under a))) (variableN Z))))

theorem hQuantN (a : M) : height (quant Z a) = S (supN (lit 3) (height a)) := by
  rw [View.quantZero,heightArrow,hNumeral]

theorem indCoreT (ok : Clean g) (u : Good a) (ka : Nine (height a) d) :
    Proves nativeB v d D g (indPack v a) (indN v)
      (arr (opened a (number Z)) (arr (hyp a) (quant Z a))) := by
  let A := opened a (number Z)
  let B := under a
  let C := under B
  let R := numeral (variableN (Z : M))
  have lo := nineBase ka
  have m := u.under
  have z := m.under
  have n := goodNumber (numFresh (Z:M)).normal
  have base : Good A := u.plug _
  have ok₁ := ok.next base.weaker
  have ok₂ := ok₁.next m.hyp.weaker
  have k : height (arr A (arr (hyp a) (quant Z a))) ≤ₚ d := by
    rw [hArr base.validity (u.hyp.arr (u.quant Z)).validity,
      hArr u.hyp.validity (u.quant Z).validity,hHyp u.validity,hQuantN]
    unfold A
    rw [hOpened u.validity]
    indBudget
  have k₁ : height (arr (hyp B) (quant Z B)) ≤ₚ d := by
    rw [hArr m.hyp.validity (m.quant Z).validity,hHyp m.validity,hQuantN,hUnder u.validity]
    indBudget
  have k₂ : height (quant Z C) ≤ₚ d := by
    rw [hQuantN,hUnder m.validity,hUnder u.validity]
    indBudget
  have k₃ : Nine (height (under C)) d := by
    rw [hUnder z.validity,hUnder m.validity,hUnder u.validity];exact ka
  have h := slotNext (slotNext (slotHere (weak g) (wk A)) (wk (hyp B))) R
  have s := slotNext (slotHere (weak (consN (wk A) (weak g))) (wk (hyp B))) R
  have eh : wk (wk (wk A)) = opened (under C) (number Z) := by
    unfold A;rw [wkOpened,wkLit,wkOpened,wkLit,wkOpened,wkLit]
  have es : wk (wk (hyp B)) = hyp (under C) := by rw [wkHyp,wkHyp]
  rw [eh] at h
  rw [es] at s
  rw [View.quantZero] at k₂
  change Proves _ _ _ _ _ _ (bindN (bindN (bindN (indAtCode v)))) _
  refine Proves.lam ?_ ok.1 base.validity (u.hyp.arr (u.quant Z)).validity k
  rw [wkArr,wkHyp,View.wkQuant]
  refine Proves.lam ?_ ok₁.1 m.hyp.validity (m.quant Z).validity k₁
  rw [View.wkQuant,View.quantZero]
  refine Proves.bindA ?_ ok₂.1 n.validity z.validity k₂
  have r := indAtT (v:=v) (ok₂.next n) z.under k₃ h s
    (numFresh (consN O (consN O D))) (slotHere ..)
  rw [show opened (under C) (variableN Z) = C from newestOpen z.1] at r
  exact r

declare_model_quote qZindBase for indBase [a]

declare_model_quote qZindAt for indAt [a, b, c]

declare_model_quote qZindPack for indPack [a, b]

#print axioms indCoreT
end Aperture.PRA.Finite.Expr.Plain
