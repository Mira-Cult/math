import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroNumPorts
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss less lessE eqvE small large leOrLt)
open BoolCode (both either)
open View (numeral num wkScope enter vNumeral nNumeral wkNumeral atNum)
variable {M : Type} [Ops M] [Model M]
open View (arr vArr hArr wkArr nArr hNumeral vAtNum hAtNum nAtNum wkAtNum)
variable {a b d v D g i j n x y z p q r t u w : M}

/-! The four query sites of the numeral iterator and its target family. -/

def testStep (x : M) :=
  arrow (atNum (wk x) (variableN Z)) (atNum (wk x) (sn (variableN Z)))
def template (x i : M) :=
  arr (testStep x) (arr (atNum x (number Z)) (atNum x i))
def nextOpen (a : M) :=
  opened (machine.shift a O O) (sn (variableN Z))
def iterType (a i : M) :=
  arr (arrow a (nextOpen a)) (arr (opened a (number Z)) (opened a i))

theorem numTemplate (i : M) :
    numeral i = uni (template (variableN Z) (wk i)) := by
  rw [numeral,template,testStep,wkVar];rfl

theorem chTestStep (u x : M) :
    changeAt u (testStep x) = testStep (changeAt u x) := by
  simp only [testStep,changeArrow,View.chAtNum,View.chWk,View.chFresh,View.chSn]

theorem chTemplate (u x i : M) :
    changeAt u (template x i) = template (changeAt u x) (changeAt u i) := by
  simp only [template,View.chArr,chTestStep,View.chAtNum,View.chNumber]

theorem wkStep (x : M) : wk (testStep x) = testStep (wk x) := by
  rw [← View.chRaise,chTestStep,View.chRaise]

theorem wkSn (x : M) : wk (sn x) = sn (wk x) := by
  rw [← View.chRaise,View.chSn,View.chRaise]

theorem nStep (m : machine.normal x) : machine.normal (testStep x) := by
  rw [← View.chNormal,chTestStep,View.chStrong m]

theorem vStep (x : M) : valid (testStep x) :=
  View.vArrow (vAtNum ..) (vAtNum ..)

theorem vTemplate (x i : M) : valid (template x i) :=
  vArr (vStep _) (vArr (vAtNum ..) (vAtNum ..))

theorem supEq (x : M) : supN x x = x := by
  rw [supN,large (leR _)]

theorem hStep (x : M) : height (testStep x) = O := by
  rw [testStep,heightArrow,hAtNum,hAtNum,supEq];rfl

theorem hTemplate (x i : M) : height (template x i) = lit 2 := by
  rw [template,hArr (vStep _) (vArr (vAtNum ..) (vAtNum ..)),hStep,
    hArr (vAtNum ..) (vAtNum ..),hAtNum,hAtNum,supEq]
  change S (supN O O) = _
  rw [supEq];rfl

theorem nNext (a : M) : machine.normal (nextOpen a) := machine.normalPlug ..

theorem nArrow (ha : machine.normal a) (hb : machine.normal b) :
    machine.normal (arrow a b) := by
  rw [← View.chNormal,changeArrow,View.chUpRaise,View.chStrong ha,View.chStrong hb]

theorem freshOpen (h : machine.normal x) : opened (variableN Z) x = x := by
  change machine.plug (variableN Z) Z x = x
  rw [Printer.plugV,Printer.replace]
  simp only [large (leR _),eqvHit _ _ rfl];exact h

declare_model_quote qZtestStep for testStep [a]

declare_model_quote qZtemplate for template [a, b]

declare_model_quote qZnextOpen for nextOpen [a] unfolding [nextOpen, opened, Printer.plug, Printer.shift, Printer.act]

declare_model_quote qZiterType for iterType [a, b]

theorem openNum (h : machine.normal i) (m : machine.normal n) :
    opened (template (variableN Z) (wk i)) n = template n i := by
  have f : machine.plug (variableN Z) Z n = n := freshOpen m
  have k : machine.plug (wk i) Z n = i := openedWk _ _ h
  rw [opened,← changePlug,chTemplate,changePlug,changePlug,f,k]

theorem ageTemplate (x i : M) : ageShift O (template x i) = template x i := by
  rw [template,ageArr (vStep _) (vArr (vAtNum ..) (vAtNum ..)),
    ageArr (vAtNum ..) (vAtNum ..),testStep,ageArrow]
  simp only [O,ageAtNum]

theorem hNext (h : valid a) : height (nextOpen a) = height a := by
  rw [nextOpen,opened,heightPlug (mobileShift h ..),heightShift h]

theorem vNext (h : valid a) : valid (nextOpen a) :=
  mobilePlug (mobileShift h ..) ..

#print axioms openNum
#print axioms hTemplate
end Aperture.PRA.Finite.Expr.Plain
