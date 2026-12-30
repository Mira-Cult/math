import PrimitiveDescent.Internal.PRDescentReviewTerm

/-! Formula well-formedness at every context. The result carries the sort
    limit unchanged, so binder checks survive closing the scope. -/
namespace DescentReview.Q
open Z3Source Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Code (E unary left right pair constant inc eqIf ltIf chooseZero one two pred
  hd tl sub add entry consCode iterate loop runTwo runIterate constEq)

open Aperture.Code (bit)
def wfF : Diagram where
  atom :=
    let t := left (left arg)
    let s := left (right (left arg))
    let x := left (right (right (left arg)))
    let y := right (right (right (left arg)))
    let c := right arg
    let target := eqIf t (constant 1) s (inc s)
    pair (left c) (chooseZero t (constant 1)
      (andB (andB (allowed c target) (has c s x)) (has c target y)))
  shift := push (right arg) (left arg)
  close :=
    let t := left arg
    let x := left (right arg)
    let y := right (right arg)
    eqIf t (constant 3) y
      (pair (left y) (andB (ltIf t (constant 7) (right x) (ltB x (left y))) (right y)))

def checkedF (c : Ctx) (a : Fm) := encode c.length (bit (a.wf c))

theorem wfF_ok : wfF.Valid context Ctx.push checkedF := by
  constructor
  · intro c s; exact push_ok (d:=c) (s:=s)
      (by simp only [clock_code]) (by simp only [clock_code])
  · intro c; simp only [wfF,clock_code,context,form,ite_true,checkedF,Fm.wf];rfl
  · intro c s x y
    simp (config:={decide:=true}) only [checkedF,Fm.wf,wfF,clock_code,context,form]
    refine congrArg (encode _) ?_
    apply andB_ok
    · apply andB_ok
      · exact allowed_ok (by simp only [clock_code,context]) (by simp [clock_code])
      · exact has_ok (by simp only [clock_code,context]) (by simp only [clock_code])
          (by simp only [clock_code])
    · exact has_ok (by simp only [clock_code,context]) (by simp [clock_code])
        (by simp only [clock_code])
  · intro c s x y
    simp (config:={decide:=true}) only [checkedF,Fm.wf,wfF,clock_code,context,form]
    refine congrArg (encode _) ?_
    apply andB_ok
    · apply andB_ok
      · exact allowed_ok (by simp only [clock_code,context]) (by simp [clock_code,SortTy.level])
      · exact has_ok (by simp only [clock_code,context]) (by simp only [clock_code])
          (by simp only [clock_code])
    · exact has_ok (by simp only [clock_code,context]) (by simp [clock_code,SortTy.level])
        (by simp only [clock_code])
  · intro c a; simp only [wfF,clock_code,requestCode,ite_true,checkedF,Fm.wf]
  all_goals
    intros
    simp (config:={decide:=true}) only [wfF,clock_code,requestCode,checkedF,Fm.wf,Ctx.push_length]
    refine congrArg (encode _) (andB_ok ?_ ?_)
    all_goals simp (config:={decide:=true}) only [clock_code,Ctx.allows]

def wf (c x : E) := right (wfF.read c x)
theorem wf_ok {c x : E} {z : Nat} {d : Ctx} {a : Fm}
    (h : unary c z = context d) (e : unary x z = form a) :
    unary (wf c x) z = bit (a.wf d) := by simp only [wf,clock_code,wfF_ok.spec h e,checkedF]
#print axioms wf_ok
end DescentReview.Q
