import StockCutViewSlots
import StockSponsorOriginalImage

/-! Recover the exact historical view Plan from the actual original root,
its authored path, and the indexed View bytes. No second role selection. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockCutViewPlan
open Aperture.Bridge (PR test)
open Aperture.Code (one two pred eqIf chooseZero runEq runChoose runOne runTwo runPred)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (root proof)
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRArithmetic (field matchTag fieldRun matchTagRun inspectNode inspectVec unaryExact)
open StockIndexedUnifiedPRArithmetic renaming unary → node1
open StockIndexedUnifiedPRPaintThin (node2 node2Exact)
open StockIndexedUnifiedPRSourceArena (sourceEncoding sourceKey)
open StockIndexedUnifiedFiniteWords (codeWord viewWord)
open StockIndexedCutTree (Frame)
open StockLazyShellLocal (View)
open StockLazyUnifiedFront (Guard)
open StockTheoryLeafEnvelope (Root)
open StockSponsor.Number (plan)
open StockSponsorOriginalImage (planAtPR planAt_exact)

def viewPlanPR : PR 2 :=
  let cfg := PR.proj 0
  let w := PR.proj 1
  let body := field w 2
  let h := field body 2
  let found := two planAtPR cfg (field h 2)
  let route := node2 11 (one StockCutViewSlots.slotsPR (field body 3)) (one pred found)
  let finish := chooseZero found .zero (node1 7 route)
  matchTag w 34 (matchTag body 23 (matchTag h 136
    (eqIf (field h 1) (field cfg 1)
      (eqIf (field h 3) (field body 1) finish .zero) .zero) .zero) .zero) .zero

theorem actual {R : Root} {k : Nat} {F : Frame} (hk : 1 < k) (v : View R k F)
    (guards : {J : Frame} → Guard R k J → Nat) :
    test viewPlanPR (root R) (codeWord (sourceEncoding (proof R.original) guards) (.view v)) =
      plan (StockSponsor.write hk (.view v)) := by
  let w := codeWord (sourceEncoding (proof R.original) guards) (.view v)
  let a := Aperture.Bridge.cons (root R) (Aperture.Bridge.cons w Fin.elim0)
  have a0 : a 0 = root R := rfl
  have a1 : a 1 = w := rfl
  change viewPlanPR.eval a = _
  unfold viewPlanPR
  simp only [matchTagRun,fieldRun,runEq,runChoose,unaryExact,node2Exact,runOne,runTwo,runPred,PR.eval,a0,a1]
  simp only [w,codeWord,viewWord,sourceEncoding,sourceKey,inspectNode,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some,ite_true,StockIndexedSourcePRHeap.root1]
  rw [planAt_exact hk v.h]
  simp only [Nat.succ_ne_zero,Nat.add_sub_cancel,ite_false,StockCutViewSlots.exact]
  rfl

#print axioms actual
end StockCutViewPlan
