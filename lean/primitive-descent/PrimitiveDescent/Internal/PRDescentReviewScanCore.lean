import PrimitiveDescent.Internal.PRDescentReviewSorts
import PrimitiveDescent.Internal.PRDescentReviewComposeCore
import PrimitiveDescent.Internal.PRDescentKit

/-! The least syntactic grade as a single literal PR expression on the
    original unannotated proof number. No loop over candidate grades. -/
namespace DescentReview.Scan
open Z3Source Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Code (E unary left right pair constant inc eqIf ltIf chooseZero one pred hd tl sub)

def countAt (d x y : E) : Nat → E
  | 1 => asForm d
  | 2 => constant 0
  | 3 | 4 | 14 | 15 | 18 | 19 => maximum (asForm d) x
  | 9 => maximum (asForm d) (maximum x y)
  | 12 | 16 | 17 => maximum x y
  | 20 | 22 => maximum (inc (left d)) (maximum (asForm (left (right d)))
      (maximum (termSlots (right (right d))) x))
  | 21 | 23 => maximum (inc (left d)) (maximum (asForm (left (right d)))
      (maximum (asSeq (right (right d))) x))
  | 24 => maximum (inc (inc (left d))) (asForm (right d))
  | 25 => inc (inc d)
  | 26 => maximum (constant 1) (asForm d)
  | 27 => maximum (inc (left d)) (termSlots (right d))
  | 28 => maximum (inc (left d)) (maximum (termSlots (left (right d)))
      (maximum (termSlots (left (right (right d)))) (asForm (right (right (right d))))))
  | 29 => constant 1
  | _ => x

def kit : Kit where
  first := fun _ => constant 0
  second := fun _ => constant 0
  finish := countAt (left (right (left (left arg)))) (left (right arg)) (right (right arg))

theorem process (p : Pf) : Eval kit.walk (encode (proof p) 0) (Support.proof p) (fuel (proof p)) := by
  induction p with
  | id a | comp _ a | ind a =>
    rw [proof]
    refine noChild (by decide) (by decide) ?_
    simp only [kit,countAt,joined,task,node,Support.proof,Support.slots,SortTy.level,clock_code]
    rw [asForm_ok (a:=a) (by simp only [clock_code])]
  | botL | ext _ | pa _ =>
    rw [proof]
    refine noChild (by decide) (by decide) ?_
    simp only [kit,countAt,joined,task,node,Support.proof,Support.slots,SortTy.level,clock_code]
  | eqRefl s x =>
    rw [proof]
    refine noChild (by decide) (by decide) ?_
    simp only [kit,countAt,joined,task,node,Support.proof,Support.slots,clock_code]
    rw [termSlots_ok (t:=x) (by simp only [clock_code])]
  | eqSubst s x y a =>
    rw [proof]
    refine noChild (by decide) (by decide) ?_
    simp only [kit,countAt,joined,task,node,Support.proof,Support.slots,clock_code]
    rw [termSlots_ok (t:=x) (by simp only [clock_code]),termSlots_ok (t:=y) (by simp only [clock_code]),
      asForm_ok (a:=a) (by simp only [clock_code])]
  | wkL a p i | wkR a p i | andL1 a p i | andL2 a p i | orR1 a p i | orR2 a p i =>
    rw [proof]
    refine singleChild (by decide) (by decide) (by decide) i (Aperture.Code.constEq 0 _) ?_
    simp only [kit,countAt,joined,task,node,Support.proof,clock_code]
    rw [asForm_ok (a:=a) (by simp only [clock_code])]
  | ctrL p i | ctrR p i | unfocusL _ p i | unfocusR _ p i
  | negL p i | negR p i | impR p i =>
    rw [proof]
    refine singleChild (by decide) (by decide) (by decide) i (Aperture.Code.constEq 0 _) ?_
    simp only [kit,countAt,joined,task,node,Support.proof,clock_code]
  | cut a p q i j =>
    rw [proof]
    refine twoChildren (by decide) (by decide) i j (Aperture.Code.constEq 0 _) (Aperture.Code.constEq 0 _) ?_
    simp only [kit,countAt,joined,task,node,Support.proof,clock_code]
    rw [asForm_ok (a:=a) (by simp only [clock_code])]
  | impL p q i j | andR p q i j | orL p q i j =>
    rw [proof]
    refine twoChildren (by decide) (by decide) i j (Aperture.Code.constEq 0 _) (Aperture.Code.constEq 0 _) ?_
    simp only [kit,countAt,joined,task,node,Support.proof,clock_code]
  | allL s a x p i | exR s a x p i =>
    rw [proof]
    refine singleChild (by decide) (by decide) (by decide) i (Aperture.Code.constEq 0 _) ?_
    simp only [kit,countAt,joined,task,node,Support.proof,Support.slots,clock_code]
    rw [asForm_ok (a:=a) (by simp only [clock_code]),termSlots_ok (t:=x) (by simp only [clock_code])]
  | allR s a q p i | exL s a q p i =>
    rw [proof]
    refine singleChild (by decide) (by decide) (by decide) i (Aperture.Code.constEq 0 _) ?_
    simp only [kit,countAt,joined,task,node,Support.proof,Support.slots,clock_code]
    rw [asForm_ok (a:=a) (by simp only [clock_code]),asSeq_ok (q:=q) (by simp only [clock_code])]

def slots : E := run kit.walk (four arg) (pair arg (constant 0))
def grade : E := sub slots (constant 2)
def inputAtMin : E := pair grade arg

theorem slots_ok (p : Pf) : unary slots (proof p) = Support.proof p :=
  runSpec (process p) (by simp only [clock_code]) (by simp only [clock_code])

theorem grade_ok (p : Pf) : unary grade (proof p) = Support.proof p - 2 := by
  rw [grade,Aperture.Code.subEq,slots_ok,Aperture.Code.constEq]

theorem pair_ok (p : Pf) : unary inputAtMin (proof p) = input (Support.proof p - 2) p := by
  rw [inputAtMin,Aperture.Code.pairEq,grade_ok,argE,input]


open Aperture.Graded.PrimitiveDescent
open Aperture.Bridge (test)

/-- The first coordinate of `inputAtMin` gives the exact least grade
    of the given tree in the family starting at two sorts. -/
theorem least (x g : Nat) (s : Seq) :
    Read.check g x = some s ↔ checkOmega x = some s ∧ unary grade x ≤ g := by
  rw [Read.check,checkOmega]
  cases h : Read.parse x with
  | none => simp
  | some p =>
    have u := (Read.parse_ok p x).mp h
    subst x
    simp only [Option.bind_some,Min.iffChecked,grade_ok]
    exact ⟨fun ⟨a,b⟩ => ⟨b,by omega⟩,fun ⟨a,b⟩ => ⟨by omega,a⟩⟩

def sharpFixed (b : E) := Encoded.compose Encoded.fixed (one (runAt b) inputAtMin)
def sharpOmega (b : E) := Encoded.compose Encoded.allGrades (one (runAt b) inputAtMin)

#print axioms slots_ok
#print axioms grade_ok
#print axioms least
end DescentReview.Scan
