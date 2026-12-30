import PrimitiveDescent.Internal.PRDescentReviewSchemas

/-! No successful-check hypothesis is needed: the evaluator computes the exact
    sequent or failure on every syntax tree, in every de Bruijn context. -/
namespace DescentReview.Q
open Z3Source Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Code (E unary left right pair constant inc eqIf ltIf chooseZero one two pred
  hd tl sub add entry consCode iterate loop runTwo runIterate constEq)

open Aperture.Code (bit)
def finish (c d x y : E) : Nat → E
  | 1 => init c d
  | 2 => bottom
  | 3 => wkL c d x
  | 4 => wkR c d x
  | 5 => ctrL x
  | 6 => ctrR x
  | 7 => swapL d x
  | 8 => swapR d x
  | 9 => cut c d x y
  | 10 => negL x
  | 11 => negR x
  | 12 => impL x y
  | 13 => impR x
  | 14 => andL1 c d x
  | 15 => andL2 c d x
  | 16 => andR x y
  | 17 => orL x y
  | 18 => orR1 c d x
  | 19 => orR2 c d x
  | 20 => allL c (left d) (left (right d)) (right (right d)) x
  | 21 => allR c (left d) (left (right d)) (right (right d)) x
  | 22 => exR c (left d) (left (right d)) (right (right d)) x
  | 23 => exL c (left d) (left (right d)) (right (right d)) x
  | 24 => comp c (left d) (right d)
  | 25 => ext c d
  | 26 => ind c d
  | 27 => eqRefl c (left d) (right d)
  | 28 => eqSubst c (left d) (left (right d)) (left (right (right d))) (right (right (right d)))
  | 29 => pa c d
  | _ => fail

def before : Nat → E
  | 21 | 23 => push (right arg) (left (left (right (left arg))))
  | _ => right arg

def machine : Kit where
  first := before
  second := fun _ => right arg
  finish := finish (right (left arg)) (left (right (left (left arg)))) (left (right arg)) (right (right arg))

theorem process (p : Pf) (k : Ctx) :
    Eval machine.walk (encode (proof p) (context k)) (ans (infer k p)) (fuel (proof p)) := by
  induction p generalizing k with
  | id _ =>
    rw [proof]
    refine noChild (by decide) (by decide) ?_
    simp only [machine,finish]
    apply init_ok
    all_goals simp only [joined,task,node,clock_code]
  | botL =>
    rw [proof]
    refine noChild (by decide) (by decide) ?_
    simp only [machine,finish]
    apply bottom_ok
  | wkL _ _ i =>
    rw [proof]
    refine singleChild (by decide) (by decide) (by decide) (i k) ?_ ?_
    · simp only [machine,before,task,clock_code]
    simp only [machine,finish]
    apply wkL_ok
    all_goals simp only [joined,task,node,clock_code]
  | wkR _ _ i =>
    rw [proof]
    refine singleChild (by decide) (by decide) (by decide) (i k) ?_ ?_
    · simp only [machine,before,task,clock_code]
    simp only [machine,finish]
    apply wkR_ok
    all_goals simp only [joined,task,node,clock_code]
  | ctrL _ i =>
    rw [proof]
    refine singleChild (by decide) (by decide) (by decide) (i k) ?_ ?_
    · simp only [machine,before,task,clock_code]
    simp only [machine,finish]
    apply ctrL_ok
    all_goals simp only [joined,task,node,clock_code]
  | ctrR _ i =>
    rw [proof]
    refine singleChild (by decide) (by decide) (by decide) (i k) ?_ ?_
    · simp only [machine,before,task,clock_code]
    simp only [machine,finish]
    apply ctrR_ok
    all_goals simp only [joined,task,node,clock_code]
  | unfocusL _ _ i =>
    rw [proof]
    refine singleChild (by decide) (by decide) (by decide) (i k) ?_ ?_
    · simp only [machine,before,task,clock_code]
    simp only [machine,finish]
    apply swapL_ok
    all_goals simp only [joined,task,node,clock_code]
  | unfocusR _ _ i =>
    rw [proof]
    refine singleChild (by decide) (by decide) (by decide) (i k) ?_ ?_
    · simp only [machine,before,task,clock_code]
    simp only [machine,finish]
    apply swapR_ok
    all_goals simp only [joined,task,node,clock_code]
  | cut _ _ _ i j =>
    rw [proof]
    refine twoChildren (by decide) (by decide) (i k) (j k) ?_ ?_ ?_
    · simp only [machine,before,task,clock_code]
    · simp only [machine,task,clock_code]
    simp only [machine,finish]
    apply cut_ok
    all_goals simp only [joined,task,node,clock_code]
  | negL _ i =>
    rw [proof]
    refine singleChild (by decide) (by decide) (by decide) (i k) ?_ ?_
    · simp only [machine,before,task,clock_code]
    simp only [machine,finish]
    apply negL_ok
    all_goals simp only [joined,task,node,clock_code]
  | negR _ i =>
    rw [proof]
    refine singleChild (by decide) (by decide) (by decide) (i k) ?_ ?_
    · simp only [machine,before,task,clock_code]
    simp only [machine,finish]
    apply negR_ok
    all_goals simp only [joined,task,node,clock_code]
  | impL _ _ i j =>
    rw [proof]
    refine twoChildren (by decide) (by decide) (i k) (j k) ?_ ?_ ?_
    · simp only [machine,before,task,clock_code]
    · simp only [machine,task,clock_code]
    simp only [machine,finish]
    apply impL_ok
    all_goals simp only [joined,task,node,clock_code]
  | impR _ i =>
    rw [proof]
    refine singleChild (by decide) (by decide) (by decide) (i k) ?_ ?_
    · simp only [machine,before,task,clock_code]
    simp only [machine,finish]
    apply impR_ok
    all_goals simp only [joined,task,node,clock_code]
  | andL1 _ _ i =>
    rw [proof]
    refine singleChild (by decide) (by decide) (by decide) (i k) ?_ ?_
    · simp only [machine,before,task,clock_code]
    simp only [machine,finish]
    apply andL1_ok
    all_goals simp only [joined,task,node,clock_code]
  | andL2 _ _ i =>
    rw [proof]
    refine singleChild (by decide) (by decide) (by decide) (i k) ?_ ?_
    · simp only [machine,before,task,clock_code]
    simp only [machine,finish]
    apply andL2_ok
    all_goals simp only [joined,task,node,clock_code]
  | andR _ _ i j =>
    rw [proof]
    refine twoChildren (by decide) (by decide) (i k) (j k) ?_ ?_ ?_
    · simp only [machine,before,task,clock_code]
    · simp only [machine,task,clock_code]
    simp only [machine,finish]
    apply andR_ok
    all_goals simp only [joined,task,node,clock_code]
  | orL _ _ i j =>
    rw [proof]
    refine twoChildren (by decide) (by decide) (i k) (j k) ?_ ?_ ?_
    · simp only [machine,before,task,clock_code]
    · simp only [machine,task,clock_code]
    simp only [machine,finish]
    apply orL_ok
    all_goals simp only [joined,task,node,clock_code]
  | orR1 _ _ i =>
    rw [proof]
    refine singleChild (by decide) (by decide) (by decide) (i k) ?_ ?_
    · simp only [machine,before,task,clock_code]
    simp only [machine,finish]
    apply orR1_ok
    all_goals simp only [joined,task,node,clock_code]
  | orR2 _ _ i =>
    rw [proof]
    refine singleChild (by decide) (by decide) (by decide) (i k) ?_ ?_
    · simp only [machine,before,task,clock_code]
    simp only [machine,finish]
    apply orR2_ok
    all_goals simp only [joined,task,node,clock_code]
  | allL _ _ _ _ i =>
    rw [proof]
    refine singleChild (by decide) (by decide) (by decide) (i k) ?_ ?_
    · simp only [machine,before,task,clock_code]
    simp only [machine,finish]
    apply allL_ok
    all_goals simp only [joined,task,node,clock_code]
  | allR s _ _ _ i =>
    rw [proof]
    refine singleChild (by decide) (by decide) (by decide) (i (k.push s)) ?_ ?_
    · apply push_ok <;> simp only [task,node,clock_code]
    simp only [machine,finish]
    apply allR_ok
    all_goals simp only [joined,task,node,clock_code]
  | exR _ _ _ _ i =>
    rw [proof]
    refine singleChild (by decide) (by decide) (by decide) (i k) ?_ ?_
    · simp only [machine,before,task,clock_code]
    simp only [machine,finish]
    apply exR_ok
    all_goals simp only [joined,task,node,clock_code]
  | exL s _ _ _ i =>
    rw [proof]
    refine singleChild (by decide) (by decide) (by decide) (i (k.push s)) ?_ ?_
    · apply push_ok <;> simp only [task,node,clock_code]
    simp only [machine,finish]
    apply exL_ok
    all_goals simp only [joined,task,node,clock_code]
  | comp _ _ =>
    rw [proof]
    refine noChild (by decide) (by decide) ?_
    simp only [machine,finish]
    apply comp_ok
    all_goals simp only [joined,task,node,clock_code]
  | ext _ =>
    rw [proof]
    refine noChild (by decide) (by decide) ?_
    simp only [machine,finish]
    apply ext_ok
    all_goals simp only [joined,task,node,clock_code]
  | ind _ =>
    rw [proof]
    refine noChild (by decide) (by decide) ?_
    simp only [machine,finish]
    apply ind_ok
    all_goals simp only [joined,task,node,clock_code]
  | eqRefl _ _ =>
    rw [proof]
    refine noChild (by decide) (by decide) ?_
    simp only [machine,finish]
    apply eqRefl_ok
    all_goals simp only [joined,task,node,clock_code]
  | eqSubst _ _ _ _ =>
    rw [proof]
    refine noChild (by decide) (by decide) ?_
    simp only [machine,finish]
    apply eqSubst_ok
    all_goals simp only [joined,task,node,clock_code]
  | pa _ =>
    rw [proof]
    refine noChild (by decide) (by decide) ?_
    simp only [machine,finish]
    apply pa_ok
    all_goals simp only [joined,task,node,clock_code]

def inferAt (c x : E) := run machine.walk (four x) (pair x c)
theorem inferAt_ok {c x : E} {z : Nat} {k : Ctx} {p : Pf} (h : unary c z = context k)
    (e : unary x z = proof p) : unary (inferAt c x) z = ans (infer k p) :=
  runSpec (process p k) (by simp only [clock_code,e]) (by simp only [clock_code,e,h])

#print axioms process
#print axioms inferAt_ok
end DescentReview.Q
