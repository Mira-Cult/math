import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroNumSlot
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss less lessE eqvE small large leOrLt)
open BoolCode (both either)
open View (numeral num wkScope enter vNumeral nNumeral wkNumeral atNum)
variable {M : Type} [Ops M] [Model M]
open View (arr vArr hArr wkArr nArr hNumeral vAtNum hAtNum nAtNum wkAtNum)
variable {a b d v D g i j n x y z p q r t u w : M}

/-! Successor reopens the previous numeral using the current predicate, then
makes one call on the current successor. The slot at age two retains the
original numeral, not a suspended call to the evaluator. -/

theorem plugSn (x i a : M) : machine.plug (sn x) i a = sn (machine.plug x i a) := by
  rw [← changePlug,View.chSn,changePlug]

theorem openStepL (u : machine.normal n) (w : machine.normal i) :
    opened (atNum (wk n) (variableN Z)) i = atNum n i := by
  rw [opened,View.plugAtNum,show machine.plug (wk n) Z i = n from openedWk _ _ u,
    show machine.plug (variableN Z) Z i = i from freshOpen w]

theorem openStepR (u : machine.normal n) (w : machine.normal i) :
    opened (atNum (wk n) (sn (variableN Z))) i = atNum n (sn i) := by
  rw [opened,View.plugAtNum,plugSn,show machine.plug (wk n) Z i = n from openedWk _ _ u,
    show machine.plug (variableN Z) Z i = i from freshOpen w]

def riseBody (n i : M) :=
  let x := digitPort (lit 2) (numeral i)
  let f := digitPort O (testStep n)
  let z := digitPort Z (atNum n (number Z))
  callAt i f (appAt (appAt (repeatAt (template n i) n x) f) z)

def riseProg : M := feedN (varN O) (feedN (feedN (replayN (varN (lit 2))) (varN O)) (varN Z))

theorem riseBodyT (u : Numeric D i) (m : machine.normal n)
    (x : At (lit 2) g (numeral i)) (f : At O g (testStep n)) (z : At Z g (atNum n (number Z)))
    (k : lit 2 ≤ₚ d) :
    Proves nativeB v d D g (riseBody n i) riseProg (atNum n (sn i)) := by
  have a := nAtNum m (machine.normalNum Z)
  have b := nAtNum m u.normal
  have y := (replayNum (v:=v) (D:=D) u.normal m k (portT x)).app (portT f) (nStep m) (nArr a b)
  have j := y.app (portT z) a b
  rw [← openStepL m u.normal] at j
  have e := Proves.apply (a:=atNum (wk n) (variableN Z)) (b:=atNum (wk n) (sn (variableN Z)))
    (portT f) j u
  rw [openStepR m u.normal] at e
  exact e

def riseLams (n i : M) :=
  lamAt (testStep n) (lamAt (atNum (wk n) (number Z)) (riseBody (wk (wk n)) (wk (wk i))))

theorem riseLamT (ok : Neat g) (k : lit 2 ≤ₚ d) (u : Numeric D i)
    (x : At Z g (numeral i)) (n : M) :
    Proves nativeB v d D g (riseLams n i) (bindN (bindN riseProg)) (template n (sn i)) := by
  refine Proves.lam (a:=testStep n) (b:=arr (atNum n (number Z)) (atNum n (sn i)))
    ?_ ok (vStep _) (vArr (vAtNum ..) (vAtNum ..)) (by
      change height (template n (sn i)) ≤ₚ d;rw [hTemplate];exact k)
  rw [wkArr,wkAtNum,wkLit,wkAtNum,wkSn]
  refine Proves.lam ?_ (cleanWeak ..) (vAtNum ..) (vAtNum ..) (by
    rw [hArr (vAtNum ..) (vAtNum ..),hAtNum,hAtNum,supEq]
    exact smallArg (j:=1) (by decide) k)
  rw [wkAtNum _ (sn _),wkSn]
  refine riseBodyT (numericWeak (numericWeak u O) O) (machine.normalShift ..) ?_ ?_ ?_ k
  · rw [← wkNumeral,← wkNumeral];exact slotNext (slotNext x _) _
  · rw [← wkStep,← wkStep];exact slotNext (slotHere ..) _
  · rw [wkAtNum,wkLit];exact slotHere ..

def risePack (i a : M) :=
  appAt (lamAt (numeral i) (introU (riseLams (variableN Z) (wk (wk i))))) a

theorem riseT (ok : Clean g) (k : lit 4 ≤ₚ d) (u : Numeric D i)
    (x : Proves nativeB v d D g w p (numeral i)) :
    Proves nativeB v d D g (risePack i w) (riseN p) (numeral (sn i)) := by
  have h := ok.next (goodNumber u.normal).weaker
  refine Proves.app (a:=numeral i) ?_ x (nNumeral u.normal) (nNumeral u.snOf.normal)
  refine Proves.lam ?_ ok.1 (vNumeral _) (vNumeral _) (by
    rw [hArr (vNumeral _) (vNumeral _),hNumeral,hNumeral,supEq];exact k)
  rw [wkNumeral (sn i),wkSn,numTemplate (sn (wk i)),wkSn]
  refine Proves.bindU ?_ h (vTemplate ..) (by
    rw [heightUni,hTemplate];exact smallArg (j:=3) (by decide) k)
  rw [wkNumeral] at h ⊢
  exact riseLamT h.weaker.raised.1 (smallArg (by decide) k)
    (numericWeak (numericWeak u O) Z) (slotRaise (slotHere ..)) _

declare_model_quote qZriseBody for riseBody [a, b]

declare_model_quote qZriseLams for riseLams [a, b]

declare_model_quote qZrisePack for risePack [a, b]

#print axioms riseT
end Aperture.PRA.Finite.Expr.Plain
