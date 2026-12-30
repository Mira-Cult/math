import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroIndPair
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

/-! The step predicate and the data packet live in the same open
family. Substitution, not an evaluator, identifies each instantiation. -/

def hyp (a : M) := quant Z (arr a (nextOpen a))
def chunk (a : M) := pkg (numeral (variableN Z)) a
def under (a : M) := machine.shift a O O

theorem Good.plug (u : Good a) (i : M) : Good (opened a i) :=
  ⟨machine.normalPlug ..,mobilePlug u.2 _ _⟩
theorem Good.under (u : Good a) : Good (Plain.under a) :=
  ⟨machine.normalShift ..,mobileShift u.2 _ _⟩
theorem Good.inc (u : Good a) : Good (nextOpen a) := u.under.plug _
theorem Good.hyp (u : Good a) : Good (Plain.hyp a) := (u.arr u.inc).quant _
theorem Good.chunk (u : Good a) : Good (Plain.chunk a) :=
  goodPkg (goodNumber (numFresh Z).normal) u

theorem hHyp (u : valid a) : height (hyp a) = S (supN (lit 3) (S (height a))) := by
  have j : valid (nextOpen a) := mobilePlug (mobileShift u _ _) _ _
  rw [hyp,View.quantZero,heightArrow,hNumeral,hArr u j,hNext u,supEq]
theorem hChunk (u : valid a) : height (chunk a) = S (S (S (supN (lit 3) (S (height a))))) := by
  rw [chunk,hPkg (vNumeral _) u,hNumeral]
theorem hUnder (u : valid a) : height (under a) = height a := heightShift u _ _

theorem wkOpened (a i : M) : wk (opened a i) = opened (under a) (wk i) := by
  have t := View.Rename.crossOpen machine a Z Z i O
  rw [addZ] at t; exact t

theorem underNext (a : M) : under (nextOpen a) = nextOpen (under a) := by
  have r : machine.shift (sn (variableN Z) : M) O O = sn (variableN Z) := by
    rw [← changeShift,show raising (O:M) O = changeUp (raising Z O) from (View.chUpRaise ..).symm,
      View.chSn,View.chFresh]
  have h := View.Rename.crossOpen machine (under a) Z O (sn (variableN Z)) O
  rw [addZero,r,under,Printer.liftJoin machine a (S O) O O O (leStep _) (by
    rw [show (O : M) ⊕ₚ O = S O by unfold O;rw [addS,addZ]];exact leR _),
    ← Printer.liftJoin machine a O O O O (leR _) (leParts _ _)] at h
  exact h

theorem wkHyp (a : M) : wk (hyp a) = hyp (under a) := by
  rw [hyp,View.wkQuant,← changeShift,View.chArr,changeShift,changeShift]
  change quant Z (arr (under a) (under (nextOpen a))) = _
  rw [underNext];rfl

theorem openChunk (u : Good a) (m : machine.normal i) :
    opened (chunk a) i = pkg (numeral i) (opened a i) := by
  rw [chunk,opened,← changePlug,chPkg _ (mNum _) u.2,changePlug,changePlug]
  exact congrArg (fun x => pkg x _) (numOpen m)

theorem nextChunk (u : Good a) :
    nextOpen (chunk a) = pkg (numeral (sn (variableN Z))) (nextOpen a) := by
  have m : under (chunk a) = chunk (under a) := by
    rw [chunk,under,← changeShift,chPkg _ (mNum _) u.2,View.chNumeral,changeShift _ _ a,
      show raising (O:M) O = changeUp (raising Z O) from (View.chUpRaise ..).symm,View.chFresh]
    rfl
  change opened (under (chunk a)) (sn (variableN Z)) = _
  rw [m];exact openChunk u.under (numFresh Z).snOf.normal

def StepAt (D g j i a b f : M) :=
  At j g (quant Z f) ∧ Numeric D i ∧ opened f i = arr a b

theorem StepAt.next (h : StepAt D g j i a b f) (t : M) :
    StepAt (consN O D) (consN t (weak g)) (S j) (wk i) (wk a) (wk b) (under f) := by
  refine ⟨?_,numericWeak h.2.1 O,?_⟩
  · have e := slotNext h.1 t
    rw [View.wkQuant] at e;exact e
  · rw [← wkOpened,h.2.2,wkArr]

theorem StepAt.start (x : At j g (hyp a)) (u : Good a) (t : M) :
    StepAt (consN O D) (consN t (weak g)) (S j) (variableN Z)
      a (nextOpen a) (under (arr a (nextOpen a))) := by
  refine ⟨?_,numFresh D,newestOpen (u.arr u.inc).1⟩
  have e := slotNext x t
  rw [hyp,View.wkQuant] at e;exact e

def doStep (j i a f : M) :=
  appAt (callAt i (digitPort j (quant Z f)) (digitPort (lit 2) (numeral i))) (digitPort O a)

theorem StepAt.use (h : StepAt D g j i a b f) (u : Good a) (l : Good b)
    (x : At (lit 2) g (numeral i)) (y : At O g a) :
    Proves nativeB v d D g (doStep j i a f) (feedN (feedN (varN j) (varN (lit 2))) (varN O)) b := by
  have t := portT (v:=v) (d:=d) (D:=D) h.1
  have e := portT (v:=v) (d:=d) (D:=D) x
  rw [View.quantZero] at t
  rw [← numOpen h.2.1.normal] at e
  have p := t.apply e h.2.1
  rw [h.2.2] at p
  unfold doStep
  rw [View.quantZero,← numOpen h.2.1.normal]
  exact p.app (portT y) u.1 l.1

declare_model_quote qZhyp for hyp [a]

declare_model_quote qZchunk for chunk [a]

declare_model_quote qZunder for under [a]

declare_model_quote qZdoStep for doStep [a, b, c, d]

#print axioms nextChunk
#print axioms StepAt.use
end Aperture.PRA.Finite.Expr.Plain
