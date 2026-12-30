import PrimitiveDescent.Internal.PRDescentReviewCanon

/-! A list fold with inherited parameter and a result synthesized on
    return, and the exact reader for side sequents and PA axiom tags. -/
namespace DescentReview.Q
open Z3Source Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Code (E unary left right pair constant inc eqIf ltIf chooseZero one two pred
  hd tl sub add entry consCode iterate loop runTwo runIterate constEq)

structure ListFold where
  nil : E
  cons : E

def ListFold.machine (f : ListFold) : Machine where
  enter := chooseZero (left arg) (out (via f.nil (right arg)))
    (ask (pair (tl (left arg)) (right arg)) (pair (hd (left arg)) (right arg)))
  back := out f.cons

def ListFold.read (f : ListFold) (l a : E) := run f.machine (four l) (pair l a)

variable {α : Type} {code : α → Nat} {f : ListFold}
structure ListFold.Valid (f : ListFold) (code : α → Nat) (a : Nat)
    (outcome : List α → Nat) : Prop where
  nil : unary f.nil a = outcome []
  cons : ∀ x xs, unary f.cons (encode (encode (code x) a) (outcome xs)) = outcome (x::xs)

variable {a : Nat} {outcome : List α → Nat}
theorem ListFold.Valid.eval (h : f.Valid code a outcome) (l : List α) :
    Eval f.machine (encode (pack (l.map code)) a) (outcome l) (fuel (pack (l.map code))) := by
  induction l with
  | nil =>
    apply leaf
    simp only [ListFold.machine,List.map_nil,pack,clock_code,ite_true,h.nil]
  | cons x xs ih =>
    refine single (k:=encode (code x) a) ?_ ih ?_ ?_
    · simp only [ListFold.machine,List.map_cons,pack,clock_code,Nat.succ_ne_zero,ite_false]
    · simp only [ListFold.machine,clock_code,h.cons]
    · simp only [List.map_cons,pack,fuel,spare];omega

theorem ListFold.Valid.spec (h : f.Valid code a outcome) {l : List α} {z : Nat} {x y : E}
    (e : unary x z = pack (l.map code)) (m : unary y z = a) :
    unary (f.read x y) z = outcome l :=
  runSpec (h.eval l) (by simp only [clock_code,e]) (by simp only [clock_code,e,m])

def canonList : ListFold where
  nil := constant 0
  cons := consCode (normalized (left (left arg))) (right arg)

theorem canonList_ok :
    canonList.Valid id 0 (fun xs => pack ((xs.map Read.readForm).map form)) where
  nil := rfl
  cons := by intro x xs; simp only [canonList,clock_code,List.map_cons,pack,id]

def normList (xs : E) := canonList.read xs (constant 0)
@[clock_code] theorem normList_ok (xs : E) (z : Nat) :
    unary (normList xs) z = pack (((unpack (unary xs z)).map Read.readForm).map form) := by
  exact canonList_ok.spec (l:=unpack (unary xs z)) (by simp [pack_unpack]) (constEq _ _)

def normSeq (s : E) := pair (normList (left s)) (normList (right s))
@[clock_code] theorem normSeq_ok (s : E) (z : Nat) :
    unary (normSeq s) z = sequent (Read.readSeq (unary s z)) := by
  simp only [normSeq,clock_code,sequent,Read.readSeq]

def normAx (x : E) := ltIf x (constant 5) x (constant 5)
@[clock_code] theorem normAx_ok (x : E) (z : Nat) :
    unary (normAx x) z = axiomNo (Read.getAx (unary x z)) := by
  rw [normAx,Aperture.Code.ltEq,constEq]
  rcases unary x z with _ | _ | _ | _ | _ | j
  all_goals first | rfl | rw [ite_eq_right (by omega)]; rfl

#print axioms normSeq_ok
#print axioms normAx_ok
end DescentReview.Q
