import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroNumIter
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss less lessE eqvE small large leOrLt)
open BoolCode (both either)
open View (numeral num wkScope enter vNumeral nNumeral wkNumeral atNum)
variable {M : Type} [Ops M] [Model M]
open View (arr vArr hArr wkArr nArr hNumeral vAtNum hAtNum nAtNum wkAtNum)
variable {a b d v D g i j n x y z p q r t u w : M}

/-! Arithmetic cast packets for the actual emitted addition and product.
Only multiplication compiles the right operand in a fresh binding context. -/

def plusStep (i : M) :=
  introA (family false i)
    (castAt (numeral (sum (wk i) (sn (variableN Z)))) (numCvt (wk i) (variableN Z))
      (risePack (sum (wk i) (variableN Z)) (digitPort Z (family false i))))

def plusPack (v i j x y : M) :=
  instPack v (family false i) j y (plusStep i)
    (castAt (numeral (sum i (number Z))) (numCvt i (number Z)) x)

theorem plusStepT (ok : Clean g) (k : lit 5 ≤ₚ d) (u : Numeric D i) :
    Proves nativeB v d D g (plusStep i) (bindN (riseN (varN Z)))
      (arrow (family false i) (numeral (sum (wk i) (sn (variableN Z))))) := by
  refine Proves.bindA ?_ ok.1 (vNumeral _) (vNumeral _) ?_
  · have x := (numericWeak u O).sumOf (numFresh _)
    have c := ok.next (goodNumber x.normal)
    exact (riseT c (smallArg (by decide) k) x (portT (slotHere ..))).cvt
      (addSuccT (numericWeak u O) (numFresh _))
  · rw [heightArrow,family,hNumeral,hNumeral,supEq]
    exact smallArg (j:=4) (by decide) k

theorem plusT (ok : Clean g) (k : lit 5 ≤ₚ d) (u : Numeric D i) (b : Numeric D j)
    (x : Proves nativeB v d D g t p (numeral i))
    (y : Proves nativeB v d D g w q (numeral j)) :
    Proves nativeB v d D g (plusPack v i j t w) (plusN v p q) (numeral (sum i j)) :=
  familyT false u b k y (plusStepT ok k u) (x.cvt (addZeroT u))

def timesStep (v i : M) :=
  introA (family true i)
    (castAt (numeral (times (wk i) (sn (variableN Z)))) (numCvt (wk i) (variableN Z))
      (plusPack v (times (wk i) (variableN Z)) (wk i)
        (digitPort Z (family true i)) (digitPort O (numeral (wk i)))))

def timesIn (v i j y : M) :=
  instPack v (family true i) j y (timesStep v i)
    (castAt (numeral (times i (number Z))) (numCvt i (number Z)) zPack)

def timesPack (v i j x y : M) :=
  appAt (lamAt (numeral i) (timesIn v (wk i) (wk j) y)) x

theorem timesStepT (ok : Clean g) (k : lit 5 ≤ₚ d) (u : Numeric D i)
    (x : At Z g (numeral i)) :
    Proves nativeB v d D g (timesStep v i) (bindN (plusN v (varN Z) (varN O)))
      (arrow (family true i) (numeral (times (wk i) (sn (variableN Z))))) := by
  refine Proves.bindA ?_ ok.1 (vNumeral _) (vNumeral _) ?_
  · have t := numericWeak u O
    have j := t.timesOf (numFresh _)
    have c := ok.next (goodNumber j.normal)
    have z := slotNext x (numeral (times (wk i) (variableN Z)))
    rw [wkNumeral] at z
    exact (plusT c k j t (portT (slotHere ..)) (portT z)).cvt (mulSuccT t (numFresh _))
  · rw [heightArrow,family,hNumeral,hNumeral,supEq]
    exact smallArg (j:=4) (by decide) k

theorem timesInT (ok : Clean g) (k : lit 5 ≤ₚ d) (u : Numeric D i) (b : Numeric D j)
    (x : At Z g (numeral i))
    (y : Proves nativeB v d D g w q (numeral j)) :
    Proves nativeB v d D g (timesIn v i j w)
      (feedN (feedN (sealN q (natWireN v)) (bindN (plusN v (varN Z) (varN O)))) zeroN)
      (numeral (times i j)) :=
  familyT true u b k y (timesStepT ok k u x)
    ((zProves ok (smallArg (by decide) k)).cvt (mulZeroT u))

theorem wkTimes (i j : M) : wk (times i j) = times (wk i) (wk j) := by
  rw [← View.chRaise,View.chTimes,View.chRaise,View.chRaise]

theorem timesT (ok : Clean g) (k : lit 5 ≤ₚ d) (u : Numeric D i) (b : Numeric D j)
    (x : Proves nativeB v d D g t p (numeral i))
    (y : Proves nativeB v d (consN O D) (consN (wk (numeral i)) (weak g))
      w q (numeral (wk j))) :
    Proves nativeB v d D g (timesPack v i j t w) (timesN v p q) (numeral (times i j)) := by
  refine Proves.app ?_ x (nNumeral u.normal) (nNumeral (u.timesOf b).normal)
  refine Proves.lam ?_ ok.1 (vNumeral _) (vNumeral _) (by
    rw [hArr (vNumeral _) (vNumeral _),hNumeral,hNumeral,supEq];exact smallArg (j:=4) (by decide) k)
  have h := ok.next (goodNumber u.normal).weaker
  rw [wkNumeral (times i j),wkTimes]
  refine timesInT h k (numericWeak u O) (numericWeak b O) ?_ y
  rw [wkNumeral];exact slotHere ..

declare_model_quote qZplusStep for plusStep [a]

declare_model_quote qZplusPack for plusPack [a, b, c, d, e]

declare_model_quote qZtimesStep for timesStep [a, b]

declare_model_quote qZtimesIn for timesIn [a, b, c, d]

declare_model_quote qZtimesPack for timesPack [a, b, c, d, e]

#print axioms plusT
#print axioms timesT
end Aperture.PRA.Finite.Expr.Plain
