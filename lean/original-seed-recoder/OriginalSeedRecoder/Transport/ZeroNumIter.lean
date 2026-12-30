import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroNumRise
import OriginalSeedRecoder.Transport.OmegaIterator
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss less lessE eqvE small large leOrLt)
open BoolCode (both either)
open View (numeral num wkScope enter vNumeral nNumeral wkNumeral atNum)
variable {M : Type} [Ops M] [Model M]
open View (arr vArr hArr wkArr nArr hNumeral vAtNum hAtNum nAtNum wkAtNum)
variable {a b d v D g i j n x y z p q r t u w : M}

theorem normalName (h : machine.normal a) : machine.normal (name a) := by
  rw [Printer.normal,shiftName,Printer.reprint _ a (S Z) Z,h]

def instPack (v a i x f z : M) :=
  appAt (appAt (insertAt (iterType a i) (name a) (natWireN v) x) f) z

theorem iterT (ha : machine.normal a) (va : valid a) (k : S (S (height a)) ≤ₚ d)
    (m : machine.normal i)
    (x : Proves nativeB v d D g w p (numeral i))
    (f : Proves nativeB v d D g t q (arrow a (nextOpen a)))
    (z : Proves nativeB v d D g u r (opened a (number Z))) :
    Proves nativeB v d D g (instPack v a i w t u)
      (feedN (feedN (sealN p (natWireN v)) q) r) (opened a i) := by
  rw [numTemplate] at x
  have l := normalName ha
  have y := iterWire v i ha va k
  rw [← openNum m l] at y
  have h := x.wire l y
  have h₀ : machine.normal (opened a (number Z)) := machine.normalPlug ..
  have h₁ : machine.normal (opened a i) := machine.normalPlug ..
  exact (h.app f (nArrow ha (nNext a)) (nArr h₀ h₁)).app z h₀ h₁

def numCvt (x y : M) := cvt x y (numeral (variableN Z)) Z

theorem numOpen (h : machine.normal x) : opened (numeral (variableN Z)) x = numeral x := by
  rw [opened,View.plugNumeral,show machine.plug (variableN Z) Z x = x from freshOpen h]

theorem numCvtT {l r : M} (a : Numeric D x) (b : Numeric D y)
    (c : Numeric D l) (e : Numeric D r)
    (law : ∀ f : M, oriented g x y f Z (opened f l) (opened f r)) :
    Cast D g (numeral r) (numeral l) (numCvt x y) := by
  refine cvtIff.mpr ⟨a,b,.inr ?_⟩
  have p := law (numeral (variableN Z))
  rw [numOpen c.normal,numOpen e.normal] at p
  exact p

theorem addZeroT (a : Numeric D x) :
    Cast D g (numeral x) (numeral (sum x (number Z))) (numCvt x (number Z)) :=
  numCvtT a (numLit ..) (a.sumOf (numLit ..)) a fun _ =>
    .inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))

theorem addSuccT (a : Numeric D x) (b : Numeric D y) :
    Cast D g (numeral (sn (sum x y))) (numeral (sum x (sn y))) (numCvt x y) :=
  numCvtT a b (a.sumOf b.snOf) (a.sumOf b).snOf fun _ =>
    .inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))

theorem mulZeroT (a : Numeric D x) :
    Cast D g (numeral (number Z)) (numeral (times x (number Z))) (numCvt x (number Z)) :=
  numCvtT a (numLit ..) (a.timesOf (numLit ..)) (numLit ..) fun _ =>
    .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))))

theorem mulSuccT (a : Numeric D x) (b : Numeric D y) :
    Cast D g (numeral (sum (times x y) x)) (numeral (times x (sn y))) (numCvt x y) :=
  numCvtT a b (a.timesOf b.snOf) ((a.timesOf b).sumOf a) fun _ =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))))

def numericOp (m : Bool) (x y : M) := if m then times x y else sum x y
def family (m : Bool) (i : M) := numeral (numericOp m (wk i) (variableN Z))

theorem openFamily (m : Bool) (u : machine.normal i) (w : machine.normal j) :
    opened (family m i) j = numeral (numericOp m i j) := by
  have a : machine.plug (wk i) Z j = i := openedWk _ _ u
  have b : machine.plug (variableN Z) Z j = j := freshOpen w
  cases m <;> simp only [family,numericOp,opened,View.plugNumeral,plugSum,plugTimes,
    a,b,Bool.false_eq_true,↓reduceIte]

theorem familyShift (m : Bool) (i : M) :
    machine.shift (family m i) O O = family m (wk i) := by
  have e : changeAt (raising O O) (variableN (Z:M)) = variableN Z :=
    (congrArg (fun z => changeAt z (variableN Z)) (View.chUpRaise Z (O:M))).symm.trans
    (View.chFresh _)
  have l : changeAt (raising O O) (wk i) = wk (wk i) := by
    rw [show (raising O O : M) = changeUp (raising Z O) from (View.chUpRaise ..).symm,
      View.chWk,View.chRaise]
  cases m <;> simp only [← changeShift,family,numericOp,View.chNumeral,View.chSum,View.chTimes,
    l,e,Bool.false_eq_true,↓reduceIte]

theorem numFresh (D : M) : Numeric (consN O D) (variableN Z) := numVar (slotZ ..)

theorem nextFamily (m : Bool) (i : M) :
    nextOpen (family m i) = numeral (numericOp m (wk i) (sn (variableN Z))) := by
  rw [nextOpen,familyShift,openFamily m (show machine.normal (wk i) from machine.normalShift ..) (numFresh (Z:M)).snOf.normal]

theorem familyNum (m : Bool) (u : Numeric D i) :
    Numeric (consN O D) (numericOp m (wk i) (variableN Z)) := by
  cases m
  · exact (numericWeak u O).sumOf (numFresh _)
  · exact (numericWeak u O).timesOf (numFresh _)

declare_model_quote qZinstPack for instPack [a, b, c, d, e, f] unfolding [instPack, name]

declare_model_quote qZnumCvt for numCvt [a, b] unfolding [numCvt, cvt]

@[omega_quote] theorem qNZFamily (m : Bool) (i : PR 1) (u : M) :
    at1 (family m i) u = family m (at1 i u) := by
  cases m <;> simp only [family,numericOp,Bool.false_eq_true,↓reduceIte,omega_quote]

theorem familyT (m : Bool) (u : Numeric D i) (b : Numeric D j)
    (k : lit 5 ≤ₚ d)
    (x : Proves nativeB v d D g w p (numeral j))
    (f : Proves nativeB v d D g t q
      (arrow (family m i) (numeral (numericOp m (wk i) (sn (variableN Z))))))
    (z : Proves nativeB v d D g a r (numeral (numericOp m i (number Z)))) :
    Proves nativeB v d D g (instPack v (family m i) j w t a)
      (feedN (feedN (sealN p (natWireN v)) q) r) (numeral (numericOp m i j)) := by
  rw [← openFamily m u.normal b.normal]
  rw [← nextFamily] at f
  rw [← openFamily m u.normal (machine.normalNum Z)] at z
  exact iterT (nNumeral (familyNum m u).normal) (vNumeral _)
    (by rw [family,hNumeral];exact k) b.normal x f z

#print axioms iterT
#print axioms familyT
end Aperture.PRA.Finite.Expr.Plain
