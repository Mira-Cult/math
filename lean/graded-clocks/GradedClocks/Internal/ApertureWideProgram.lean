import GradedClocks.Internal.ApertureWideKernel

/-! A single PR comparator for a fixed grade ceiling and *all* widths.
The first digit chooses d. Remaining digits describe a literal history
of the unjoined physical block at d. Invalid words come first. -/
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

open Aperture.Descent Aperture.Tree

def accept (g : Nat) (d t : E) :=
  one liveTest (two (iterate (advance (kernel g))) t
    (pair t (inc (pair d (constant Code.initial)))))

def legalCode (g : Nat) : PR 1 :=
  chooseZero (.proj 0) (constant 1) (accept g (hd (.proj 0)) (tl (.proj 0)))

def program (g : Nat) : PR 2 :=
  let y : PR 2 := .proj 0
  let x : PR 2 := .proj 1
  let a := one (legalCode g)
  chooseZero (a y) (chooseZero (a x) (ltIf y x (inc .zero) .zero) (inc .zero))
    (chooseZero (a x) .zero compareWords)

noncomputable def board (g : Nat) := Tree.node fun d => Graded.cap g d true
noncomputable def historyOrder (g : Nat) := order (board g)

theorem acceptSpec (g : Nat) (d t : E) (s : Nat) :
    unary (accept g d t) s =
      if valid (Graded.cap g (unary d s) true) (unpack (unary t s)) then 1 else 0 := by
  have h := Code.legalLoop (transition g (unary d s)) (unary t s) (unary t s)
    (Nat.le_refl _) Graded.start
  rw [Code.legalExact _ _ _ (Graded.accessible (clockStops _ _))] at h
  have ext (p x : E) : unary (one p x) s = unary p (unary x s) := runOne _ _ _
  rw [accept,ext,applyTwo,pairEq,incEq,pairEq,constEq,runIterate]
  exact h

theorem legalCodeExact (g w : Nat) :
    unary (legalCode g) w = if valid (board g) (unpack w) then 1 else 0 := by
  rw [legalCode,zeroEq,varEq,constEq]
  cases w with
  | zero => simp only [unpack,valid,ite_true]
  | succ w =>
    simp only [Nat.succ_ne_zero,ite_false,acceptSpec,hdEq,tlEq,varEq,Nat.add_sub_cancel,
      unpack,board,valid]

theorem decides (g y x : Nat) : test (program g) y x =
    if (historyOrder g).lt y x then 1 else 0 := by
  unfold test program
  simp only [runChoose,runOne,legalCodeExact,runLt,runInc]
  change (if (if valid (board g) (unpack y) then 1 else 0 : Nat) = 0 then
    (if (if valid (board g) (unpack x) then 1 else 0 : Nat) = 0 then
      (if y < x then 1 else 0) else 1) else
    (if (if valid (board g) (unpack x) then 1 else 0 : Nat) = 0 then 0
      else test compareWords y x)) =
    if earlier (board g) y x then 1 else 0
  rw [Aperture.Code.compareExact]
  cases hy : valid (board g) (unpack y) <;>
    cases hx : valid (board g) (unpack x) <;> simp [earlier,hx,hy]

theorem historyStrict (g : Nat) :
    board g ≼ descent (historyOrder g) ∧ Earlier (board g) (descent (historyOrder g)) := by
  have sub := compareRanks (historyOrder g) (labelBound (labels (board g)))
    (checkCovers (historyOrder g) (label []))
  exact ⟨Tree.trans sub (child _ _),fun rev =>
    strict (check (historyOrder g)) (label []) (Tree.trans rev sub)⟩

#print axioms transition
#print axioms legalCodeExact
#print axioms decides
#print axioms historyStrict

end Aperture.Graded.Wide
