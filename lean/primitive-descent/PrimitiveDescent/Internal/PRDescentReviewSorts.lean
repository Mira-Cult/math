import PrimitiveDescent.Internal.PRDescentDiagram
import PrimitiveDescent.Internal.PRDescentProofCode
import ArithmeticCalculus.Support

/-! Primitive-recursive slot counts, without assuming any syntax has been
    typechecked. In particular an ill-sorted term is not projected away. -/
namespace DescentReview.Scan
open Z3Source Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Code (E unary left right pair constant inc eqIf ltIf chooseZero one pred hd tl sub)

def termSlots (x : E) := inc (left x)

theorem termSlots_ok {x : E} {z : Nat} {t : Tm}
    (h : unary x z = term t) : unary (termSlots x) z = Support.term t := by
  cases t <;> simp only [termSlots,Support.term,term,Support.slots,SortTy.level,h,clock_code]

def diagram : Diagram where
  atom :=
    let t := left (left arg)
    let s := left (right (left arg))
    let data := right (right (left arg))
    chooseZero t (constant 0)
      (maximum (eqIf t (constant 1) (inc s) (inc (inc s)))
        (maximum (termSlots (left data)) (termSlots (right data))))
  shift := constant 0
  close :=
    let t := left arg
    let x := left (right arg)
    let y := right (right arg)
    eqIf t (constant 3) y (maximum (ltIf t (constant 7) x (inc x)) y)

theorem diagram_ok :
    diagram.Valid (fun _ : Unit => 0) (fun e _ => e) (fun _ => Support.formula) where
  shift := by intros; simp only [diagram,clock_code]
  onBot := by intro; simp only [diagram,form,Support.formula,clock_code,ite_true]
  onEq := by
    intro e s x y
    simp (config := {decide:=true}) only [diagram,form,Support.formula,Support.slots,clock_code]
    rw [termSlots_ok (t:=x) (by simp only [clock_code]),termSlots_ok (t:=y) (by simp only [clock_code])]
  onMem := by
    intro e s x y
    simp (config := {decide:=true}) only [diagram,form,Support.formula,Support.slots,SortTy.level,clock_code]
    rw [termSlots_ok (t:=x) (by simp only [clock_code]),termSlots_ok (t:=y) (by simp only [clock_code])]
  onNeg := by intros; simp (config := {decide:=true}) only [diagram,requestCode,Support.formula,clock_code]
  onImp := by intros; simp (config := {decide:=true}) only [diagram,requestCode,Support.formula,clock_code]
  onAnd := by intros; simp (config := {decide:=true}) only [diagram,requestCode,Support.formula,clock_code]
  onOr := by intros; simp (config := {decide:=true}) only [diagram,requestCode,Support.formula,clock_code]
  onAll := by intros; simp (config := {decide:=true}) only [diagram,requestCode,Support.formula,Support.slots,clock_code]
  onEx := by intros; simp (config := {decide:=true}) only [diagram,requestCode,Support.formula,Support.slots,clock_code]

def asForm (x : E) := diagram.read (constant 0) x

theorem asForm_ok {x : E} {z : Nat} {a : Fm} (h : unary x z = form a) :
    unary (asForm x) z = Support.formula a :=
  diagram_ok.spec (e:=()) (Aperture.Code.constEq 0 z) h

def spine : Machine where
  enter := chooseZero arg (out (constant 0)) (ask (tl arg) (asForm (hd arg)))
  back := out (maximum (left arg) (right arg))

theorem spine_ok (xs : List Fm) :
    Eval spine (pack (xs.map form)) (Support.formulas xs) (fuel (pack (xs.map form))) := by
  induction xs with
  | nil =>
    apply leaf
    simp only [spine,List.map_nil,Support.formulas,pack,clock_code,ite_true]
  | cons x xs ih =>
    refine single (k:=Support.formula x) ?_ ih ?_ ?_
    · rw [List.map_cons,pack]
      simp only [spine,clock_code,Nat.succ_ne_zero,ite_false]
      rw [asForm_ok (a:=x) (by simp only [clock_code,Nat.add_sub_cancel])]
    · simp only [spine,Support.formulas,clock_code]
    · simp only [List.map_cons,pack,fuel,spare];omega

def asList (x : E) := run spine (four x) x

theorem asList_ok {x : E} {z : Nat} {xs : List Fm} (h : unary x z = pack (xs.map form)) :
    unary (asList x) z = Support.formulas xs :=
  runSpec (spine_ok xs) (by simp only [clock_code,h]) h

def asSeq (x : E) := maximum (asList (left x)) (asList (right x))
theorem asSeq_ok {x : E} {z : Nat} {q : Seq} (h : unary x z = sequent q) :
    unary (asSeq x) z = Support.side q := by
  rw [asSeq,maxSpec,asList_ok (xs:=q.ant) (by simp only [clock_code,h,sequent]),
    asList_ok (xs:=q.suc) (by simp only [clock_code,h,sequent])]
  rfl

#print axioms asSeq_ok
end DescentReview.Scan
