import GradedClocks.ClosedOpening.Numerical.Interface

/-!
# Exact digit check and decision for a numerical stencil

Search terms · canonical Wire digit | stored stencil budget | arrow children |
wire rejection | full payload | primitive recursive decision

The child budget is inherited from the stored budget, which may exceed
the height of the tree. Neither the width nor a roster of stencils is
an input of the program.
-/
set_option autoImplicit false

namespace Aperture.Graded.Port.Numerical
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.Graded.Raw

/-- The same hit needs a different digit when its budget is positive. -/
def wireDigitPR : PR 1 :=
  let input : E := .proj 0
  let t := right input
  let c := left t
  let hit := chooseZero (left input) (inc (right t)) (add (right t) (constant 3))
  chooseZero c (constant 0)
    (eqIf c (constant 1) hit (eqIf c (constant 2) (constant 1) (constant 2)))

/-- The two leaf codes are already decision codes. An arrow records
the domain and codomain subtrees separately in that order. -/
def wireChildrenPR : PR 1 :=
  let input : E := .proj 0
  let child := pair (one pred (left input))
  let t := right input
  let c := left t
  let subtrees := right t
  eqIf c (constant 2)
    (pair c (pair (child (left subtrees)) (child (right subtrees))))
    (eqIf c (constant 3) (pair c (child subtrees)) t)

theorem wireDigitPR_exact (w : Stencil 0) :
    unary wireDigitPR (stencilEncode w) = Raw.wireCode w := by
  obtain ⟨h,u,s⟩ := w
  cases u <;> simp (config := { decide := true }) only
    [wireDigitPR, clock_code, stencilEncode, treeEncode, Raw.wireCode]

theorem wireChildrenPR_exact (w : Stencil 0) :
    unary wireChildrenPR (stencilEncode w) = decisionCode (Raw.decide w) := by
  obtain ⟨h,u,s⟩ := w
  cases u <;> simp (config := { decide := true }) only
    [wireChildrenPR, clock_code, stencilEncode, treeEncode, Raw.decide, decisionCode]

/-- Zero denotes an illegal digit. A canonical digit returns the
successor of the code of the actual decision, including its children. -/
def wireDecisionPR : PR 2 :=
  eqIf (.proj 1) (one wireDigitPR (.proj 0)) (inc (one wireChildrenPR (.proj 0))) .zero

theorem wireDecisionPR_all (w : Stencil 0) (a : Nat) :
    test wireDecisionPR (stencilEncode w) a = wireAnswer w a := by
  unfold test wireDecisionPR
  rw [runEq,runOne,runInc,runOne]
  change (if a = unary wireDigitPR (stencilEncode w) then
    unary wireChildrenPR (stencilEncode w) + 1 else 0) = _
  rw [wireDigitPR_exact,wireChildrenPR_exact,wireAnswer]

theorem wireDecisionPR_exact (d : Nat) : WireExact d wireDecisionPR :=
  fun w _ a => wireDecisionPR_all w a

theorem wireDecisionPR_legal (w : Stencil 0) (a : Nat) :
    test wireDecisionPR (stencilEncode w) a ≠ 0 ↔ a = Raw.wireCode w := by
  rw [wireDecisionPR_all, wireAnswer]
  split <;> simp_all

theorem wireDecisionPR_hit (h a : Nat) :
    test wireDecisionPR (stencilEncode ⟨h, .hit 0, Nat.zero_le _⟩) a ≠ 0 ↔
      a = (if h = 0 then 1 else 3) := by
  rw [wireDecisionPR_legal]
  rfl

/-- Reading both returned children recovers the original ordered pair
of trees with the inherited budget on each child. -/
theorem wireDecisionPR_arrow (u v : Wire 0) (h : Nat) (fits : (Wire.arr u v).height ≤ h) :
    let w : Stencil 0 := ⟨h, .arr u v, fits⟩
    let result := test wireDecisionPR (stencilEncode w) 1
    let children := decode (decode (result - 1)).2
    (decode children.1, decode children.2) =
      ((h - 1, treeEncode u), (h - 1, treeEncode v)) := by
  simp only [wireDecisionPR_all, wireAnswer, Raw.wireCode, ↓reduceIte]
  simp only [decisionCode, Raw.decide, stencilEncode, Nat.add_sub_cancel, decoded]

end Aperture.Graded.Port.Numerical
