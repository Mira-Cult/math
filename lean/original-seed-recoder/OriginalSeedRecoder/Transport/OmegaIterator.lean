import OriginalSeedRecoder.Transport.ZeroNumBase
import OriginalSeedRecoder.Transport.OmegaStencils
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer (arrN blankN hitN boxN)
open Exec (eqv eqvHit eqvMiss less leOrLt)
open View (numeral atNum arr vArr vAtNum hArr hAtNum vWk hWk vArrow vUni supSame supZero)
variable {M : Type} [Ops M] [Model M]
variable {v d a b c x y z i : M}


/-! The four actual numeral query sites, including the two under the
step binder and two at distinct arguments. -/

theorem latestRaise (p : Printer) (x k : M) :
    p.plug (p.shift x (S k) O) k (variableN Z) = p.shift x k Z := by
  refine byFour (fun x i _ _ _ =>
      p.plug (p.shift x (S i) O) i (variableN Z) = p.shift x i Z) ?_ ?_ ?_ ?_ x k Z Z Z
  · unfold Printer.shift Printer.plug Printer.act variableN;cert_matrix
  · intro i _ _ _;rw [Printer.shiftZ,Printer.plugZ,Printer.shiftZ]
  · intro t l r i _ _ _ h
    rw [Printer.shiftAt p h,Printer.plugV,Printer.shiftAt p h,shiftZero]
    rcases leOrLt (S i) (G t) with j|j
    · rw [Printer.shiftHigh j,O,addS,addZ,Printer.substHigh p
        (leSucc (leTrans (leStep i) j)),predS]
    · rw [Printer.shiftLow j]
      rcases ltOrEq (lePred j) with e|e
      · rw [Printer.substLow _ e]
      · rw [e,Printer.substEq,Printer.shiftVar,Printer.shiftHigh (leR _),addZero]
  · intro t l r i _ _ _ h il ir
    rw [Printer.shiftNode _ h,Printer.plugSmart _ h,Printer.shiftNode _ h,adv_suc,il,ir]

theorem newestOpen (n : machine.normal a) :
    opened (machine.shift a O O) (variableN Z) = a :=
  (latestRaise machine a Z).trans n

theorem vOpened (h : valid a) (i : M) : valid (opened a i) := mobilePlug h Z i
theorem hOpened (h : valid a) (i : M) : height (opened a i) = height a := heightPlug h Z i

theorem iterWire (v i : M) (u : machine.normal a) (t : valid a)
    (k : S (S (height a)) ≤ₚ d) :
    Wired nativeB v d (natWireN v) (template (name a) i) (iterType a i) := by
  have l := leTrans (leStep _) k
  have m := leTrans (leStep _) l
  have s : View.Wire v d (arrN (hitWN v O) (hitWN v O)) Z
      (testStep (name a)) (arrow a (nextOpen a)) := by
    refine View.wireArrow (View.hitZero v ?_ t m)
      (View.hitZero v ?_ (vNext t) (by rw [hNext t];exact m)) ?_ ?_
    · change read (args (machine.shift (name a) Z O) (variableN Z)) a
      rw [shiftName,readArgs];exact (newestOpen u).symm
    · change read (args (machine.shift (name a) Z O) (sn (variableN Z))) (nextOpen a)
      rw [shiftName,readArgs];rfl
    · change height (testStep _) ≤ₚ d
      rw [hStep];exact leTrans (leSucc (leZ _)) l
    · rw [heightArrow,hNext t,supSame];exact l
  apply View.Wire.out
  refine View.wireArr s
    (View.wireArr (View.hitZero v ((readArgs ..).mpr rfl) (vOpened t (number Z)) ?_)
      (View.hitZero v ((readArgs ..).mpr rfl) (vOpened t i) ?_) ?_ ?_) ?_ ?_
  · rw [hOpened t];exact m
  · rw [hOpened t];exact m
  · rw [hArr (vAtNum ..) (vAtNum ..),hAtNum,hAtNum,supSame];exact leTrans (leSucc (leZ _)) l
  · rw [hArr (vOpened t _) (vOpened t _),hOpened t,hOpened t,supSame];exact l
  · change height (template _ i) ≤ₚ d
    rw [hTemplate];exact leTrans (leSucc (leSucc (leZ _))) k
  · rw [hArr (vArrow t (vNext t)) (vArr (vOpened t _) (vOpened t _)),
      hArr (vOpened t _) (vOpened t _),hOpened t,hOpened t,heightArrow,hNext t,
      supSame,supSame];exact k

#print axioms newestOpen
#print axioms iterWire
end Aperture.PRA.Finite.Expr.Plain
