import PrimitiveDescent.Internal.PRDescentReviewSpine

/-! Boolean tests and the context code. Pushing a disallowed sort leaves the
    context unchanged, just as in the executable source checker. -/
namespace DescentReview.Q
open Z3Source Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Code (E unary left right pair constant inc eqIf ltIf chooseZero one two pred
  hd tl sub add entry consCode iterate loop runTwo runIterate constEq)

open Aperture.Code (bit)
def cond (x a b : E) := chooseZero x b a
def andB (x y : E) := cond x y (constant 0)
def eqB (x y : E) := eqIf x y (constant 1) (constant 0)
def ltB (x y : E) := ltIf x y (constant 1) (constant 0)

theorem cond_ok {c : E} {z : Nat} {b : Bool} (h : unary c z = bit b) (x y : E) :
    unary (cond c x y) z = if b then unary x z else unary y z := by
  rw [cond,Aperture.Code.zeroEq,h]
  cases b <;> rfl

theorem andB_ok {x y : E} {s : Nat} {a b : Bool}
    (h : unary x s = bit a) (k : unary y s = bit b) :
    unary (andB x y) s = bit (a && b) := by
  rw [andB,cond_ok h,k,constEq]
  cases a <;> rfl

@[clock_code] theorem eqB_ok (x y : E) (z : Nat) :
    unary (eqB x y) z = bit (decide (unary x z = unary y z)) := by
  simp only [eqB,clock_code,Aperture.Code.bit,decide_eq_true_eq]

@[clock_code] theorem ltB_ok (x y : E) (z : Nat) :
    unary (ltB x y) z = bit (decide (unary x z < unary y z)) := by
  simp only [ltB,clock_code,Aperture.Code.bit,decide_eq_true_eq]

def context (c : Ctx) := encode c.length (pack c)
def allowed (c i : E) := ltB i (left c)
def depth (c i : E) := entry (right c) i

variable {c i : E} {z : Nat} {d : Ctx} {s : SortTy}
theorem allowed_ok (h : unary c z = context d) (e : unary i z = s.level) :
    unary (allowed c i) z = bit (d.allows s) := by simp only [allowed,Ctx.allows,clock_code,e,h,context]

theorem depth_ok (h : unary c z = context d) (e : unary i z = s.level) :
    unary (depth c i) z = d.depth s := by
  rw [depth,atSpec (l:=d) (by simp only [clock_code,h,context]) e]
  rfl

theorem edit (j : Nat) (l : List Nat) :
    (if j < l.length then
      changeAt (l[j]?.getD 0 + 1 + 1) j (changeAt 0 j l)
      else l) = Z3Source.incAt j l := by
  induction l generalizing j with
  | nil => cases j <;> rfl
  | cons x l ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff,List.getElem?_cons_succ,changeAt,Z3Source.incAt]
      rw [← ih j]
      split <;> rfl

def push (c i : E) :=
  let xs := right c
  pair (left c) (ltIf i (left c) (update (inc (inc (depth c i))) i
    (update (constant 0) i xs)) xs)

theorem push_ok (h : unary c z = context d) (e : unary i z = s.level) :
    unary (push c i) z = context (d.push s) := by
  have xs : unary (right c) z = pack d := by simp only [clock_code,h,context]
  have a : unary (left c) z = d.length := by simp only [clock_code,h,context]
  rw [push,Aperture.Code.pairEq,Aperture.Code.ltEq,a,e,xs,updateSpec
    (by rw [Aperture.Code.incEq,Aperture.Code.incEq,depth_ok h e]) e (updateSpec (constEq 0 z) e xs)]
  rw [context,Ctx.push_length,Ctx.push,← edit,apply_ite pack]
  rfl

def zeros := consCode (constant 0) arg
theorem zeroSteps (k : Nat) :
    loop (unary zeros) k 0 = pack (List.replicate k 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [loop,ih,List.replicate_succ,pack]
    simp only [zeros,clock_code]

def emptyCtx (k : E) := pair k (two (iterate zeros) k (constant 0))
theorem emptyCtx_ok (k : E) (z : Nat) : unary (emptyCtx k) z = context (Ctx.empty (unary k z)) := by
  rw [emptyCtx,Aperture.Code.pairEq,context,Ctx.empty,List.length_replicate]
  unfold unary
  rw [runTwo,runIterate,Aperture.Code.runConstant,zeroSteps]

#print axioms push_ok
#print axioms emptyCtx_ok
end DescentReview.Q
