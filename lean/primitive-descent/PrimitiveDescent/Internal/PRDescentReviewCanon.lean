import PrimitiveDescent.Internal.PRDescentReviewCourse
import PrimitiveDescent.Internal.PRDescentKit

/-! Re-encode every raw field after bounded parsing. Matching the original
    code is a primitive-recursive check for exact non-padded grammar. -/
namespace DescentReview.Q
open Z3Source Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Code (E unary left right pair constant inc eqIf ltIf chooseZero one two pred
  hd tl sub add entry consCode iterate loop runTwo runIterate constEq)

open Read (getNum readNum readTerm getForm readForm)

@[clock_code] theorem frameRaw (s : E) (n : Nat) :
    (decode (frame s n)).1 = n := by rw [frame,decoded]

def numStep : E :=
  let t := left (left arg)
  let d := right (left arg)
  chooseZero t (pair t d)
    (eqIf t (constant 1) (pair t (constant 0))
    (eqIf t (constant 2) (pair t (backAt d))
      (pair (eqIf t (constant 3) t (constant 4))
        (pair (backAt (left d)) (backAt (right d))))))

def normNum := course numStep

theorem normNum_ok (x k : Nat) (h : x < k) :
    unary normNum x = num (getNum k x) := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    obtain ⟨t,d,rfl⟩ := splitN x
    unfold normNum at ih ⊢
    rw [current,getNum]
    rw (config := {occs := .pos [1]}) [numStep]
    cases t with
    | zero => simp only [num,clock_code,ite_true]
    | succ t =>
      have lo := Read.bound (t+1) d
      cases t with
      | zero => simp (config := {decide:=true}) only [num,clock_code]
      | succ t =>
        cases t with
        | zero =>
          simp (config := {decide:=true}) only [num,clock_code]
          rw [readBack (i:=d) (by simp only [clock_code]) (by grind),ih _ (by omega)]
        | succ t =>
          obtain ⟨u,v,rfl⟩ := splitN d
          have := Read.bound u v
          cases t <;>
            simp [num,clock_code] <;>
            rw [readBack (i:=u) (by simp only [clock_code]) (by grind),
              readBack (i:=v) (by simp only [clock_code]) (by grind),
              ih _ (by omega),ih _ (by omega)]

def normTerm (x : E) := chooseZero (left x) (pair (constant 0) (via normNum (right x))) x

@[clock_code] theorem normTerm_ok (x : E) (z : Nat) :
    unary (normTerm x) z = term (readTerm (unary x z)) := by
  obtain ⟨t,d,e⟩ := splitN (unary x z)
  cases t <;> simp only [normTerm,Read.readTerm,term,SortTy.level_ofLevel,e,clock_code,
      Nat.succ_ne_zero,ite_true,ite_false]
  rw [normNum_ok d (d+1) (Nat.lt_succ_self d)]
  rfl


/-- Fixed finite dispatch, including a chosen default. -/
def select (tag : E) (k : Nat) (arm : Nat → E) (fallback : E) :=
  ltIf tag (constant (k+1)) (menu tag arm k) fallback

theorem select_ok {tag : E} {k : Nat} {arm : Nat → E} {fallback : E} {z i : Nat}
    (h : unary tag z = i) (b : i ≤ k) :
    unary (select tag k arm fallback) z = unary (arm i) z := by
  rw [select,Aperture.Code.ltEq,h,constEq,ite_eq_left (by omega),menuSpec _ h b]

theorem select_bad {tag : E} {k : Nat} {arm : Nat → E} {fallback : E} {z : Nat}
    (h : k < unary tag z) :
    unary (select tag k arm fallback) z = unary fallback z := by
  rw [select,Aperture.Code.ltEq,constEq,ite_eq_right (by omega)]

def fmArm (j : Nat) : E :=
  let d := right (left arg)
  let u := left d
  let v := right d
  let t := constant j
  match j with
  | 0 => constant 0
  | 1 | 2 => pair t (pair u (pair (normTerm (left v)) (normTerm (right v))))
  | 3 => pair t (backAt d)
  | 4 | 5 | 6 => pair t (pair (backAt u) (backAt v))
  | _ => pair t (pair u (backAt v))

def fmStep : E := select (left (left arg)) 7 fmArm (fmArm 8)
def normForm := course fmStep

theorem normForm_ok (x k : Nat) (h : x < k) :
    unary normForm x = form (getForm k x) := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    obtain ⟨t,d,rfl⟩ := splitN x
    obtain ⟨u,v,rfl⟩ := splitN d
    unfold normForm at ih ⊢
    rw [current,getForm]
    rw (config := {occs:=.pos [1]}) [fmStep]
    have key : unary (left (left arg)) (frame fmStep (encode t (encode u v))) = t := by
      simp only [clock_code]
    rcases t with _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | rw [select_ok key (by decide)] | rw [select_bad (by rw [key];omega)]
    all_goals simp only [form,fmArm,SortTy.level_ofLevel,clock_code]
    · rfl
    · rw [readBack (i:=encode u v) (by simp only [clock_code]) (by grind),ih _ (by grind)]
    all_goals try rw [readBack (a:=left (right (left arg))) (i:=u) (by simp only [clock_code]) (by grind),ih _ (by grind)]
    all_goals rw [readBack (i:=v) (by simp only [clock_code]) (by grind),ih _ (by grind)]

def normalized (x : E) := via normForm x

@[clock_code] theorem normalized_ok (x : E) (z : Nat) :
    unary (normalized x) z = form (readForm (unary x z)) := by
  rw [normalized,oneE,normForm_ok _ (_+1) (Nat.lt_succ_self _)]
  rfl

#print axioms normNum_ok
#print axioms normTerm_ok
#print axioms normForm_ok
end DescentReview.Q
