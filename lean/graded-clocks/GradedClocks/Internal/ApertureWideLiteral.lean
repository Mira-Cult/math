import GradedClocks.Internal.ApertureWideOmega

/-! Literal rootless history order. Code y denotes unpack (y+1), so
the empty top alone is omitted. Grade zero is retained and all
invalid codes occupy a single numeric initial segment. -/
namespace Aperture.Graded.Wide
open Aperture.Bridge
open Aperture.Batch hiding bit
open Aperture.KB hiding legal legalExact
open Aperture.Code (E unary one two left right pair hd tl inc pred constant consCode
  chooseZero eqIf neg sub remainder fifth revStep revMap mapCode iterate loop
  liveTest advance compareWords ltIf runOne runPair runTwo runChoose runInc
  runHd runTl runLt runConstant runIterate constEq varEq pairEq leftEq rightEq
  consEq tlEq hdEq incEq zeroEq ifEq predEq)
open Aperture.Graded.Code (V frame make makeGuard link box pool readPool
  prepend ret push guardedCall closureCall tag args block signal pin gapCode liftCode
  transportCode instr stack state retEq pushEq makeEq applyTwo)


open Aperture.Descent

noncomputable def literalOrder : Order where
  lt y x := (KB.order (capOmega true)).lt (y+1) (x+1)
  test y x := (KB.order (capOmega true)).test _ _
  irrefl _ := (KB.order (capOmega true)).irrefl _
  trans a b := (KB.order (capOmega true)).trans a b
  total y x := by
    rcases (KB.order (capOmega true)).total (y+1) (x+1) with e|u|v
    · exact .inl (Nat.succ.inj e)
    · exact .inr (.inl u)
    · exact .inr (.inr v)
  wf := InvImage.wf Nat.succ (KB.order (capOmega true)).wf

def literalValid : PR 1 :=
  Dynamic.legal (left (.proj 0)) (right (.proj 0))

theorem literalValidEq (n : Nat) :
    unary literalValid n = if valid (capOmega true) (unpack (n+1)) then 1 else 0 := by
  rw [literalValid,Dynamic.legalSpec,leftEq,rightEq,varEq,legalCodeExact]
  simp only [unpack,capOmega,valid,board]
  rfl

def literal : PR 2 :=
  let y : PR 2 := .proj 0
  let x : PR 2 := .proj 1
  let a := one literalValid
  chooseZero (a y) (chooseZero (a x) (ltIf y x (inc .zero) .zero) (inc .zero))
    (chooseZero (a x) .zero (two compareWords (inc y) (inc x)))

theorem literalSpec (y x : Nat) : test literal y x =
    if literalOrder.lt y x then 1 else 0 := by
  unfold test literal
  simp only [runChoose,runOne,literalValidEq,runLt,runInc,runTwo]
  change (if (if valid (capOmega true) (unpack (y+1)) then 1 else 0 : Nat) = 0 then
    (if (if valid (capOmega true) (unpack (x+1)) then 1 else 0 : Nat) = 0 then
      (if y < x then 1 else 0) else 1) else
    (if (if valid (capOmega true) (unpack (x+1)) then 1 else 0 : Nat) = 0 then 0
      else test compareWords (y+1) (x+1))) =
    if earlier (capOmega true) (y+1) (x+1) then 1 else 0
  rw [Aperture.Code.compareExact]
  cases hy : valid (capOmega true) (unpack (y+1)) <;>
    cases hx : valid (capOmega true) (unpack (x+1)) <;> simp [earlier,hx,hy]

#print axioms literalSpec

end Aperture.Graded.Wide
