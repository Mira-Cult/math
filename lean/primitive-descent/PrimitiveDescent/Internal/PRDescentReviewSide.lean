import PrimitiveDescent.Internal.PRDescentReviewFormula
import PrimitiveDescent.Internal.PRDescentReviewChange

/-! Formula lists and complete sequents, including failure of an out-of-range unfocus. -/
namespace DescentReview.Q
open Z3Source Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Code (E unary left right pair constant inc eqIf ltIf chooseZero one two pred
  hd tl sub add entry consCode iterate loop runTwo runIterate constEq)

open Aperture.Code (bit)
def side (l : List Fm) := pack (l.map form)
theorem sameForm {a b : Fm} : form a = form b ↔ a = b :=
  ⟨fun h => by simpa only [Read.readForm_ok] using congrArg Read.readForm h,congrArg form⟩
theorem sameSide {l r : List Fm} : side l = side r ↔ l = r :=
  ⟨fun h => by simpa only [side,unpack_pack,Read.readList_ok] using congrArg (fun u => (unpack u).map Read.readForm) h,congrArg side⟩
theorem sameSeq {a b : Seq} : sequent a = sequent b ↔ a = b :=
  ⟨fun h => by simpa only [Read.readSeq_ok] using congrArg Read.readSeq h,congrArg sequent⟩

def allWf : ListFold where
  nil := constant 1
  cons := andB (wf (right (left arg)) (left (left arg))) (right arg)
def liftAll : ListFold where
  nil := constant 0
  cons := consCode (lift (right (left arg)) (constant 0) (left (left arg))) (right arg)
def size : ListFold where
  nil := constant 0
  cons := inc (right arg)

theorem allWf_ok (c : Ctx) : allWf.Valid form (context c) (fun l => bit (l.all (Fm.wf c))) where
  nil := rfl
  cons := by
    intro x xs
    simp only [List.all_cons]
    exact andB_ok (wf_ok (by simp only [clock_code]) (by simp only [clock_code])) (by simp only [clock_code])
theorem liftAll_ok (s : SortTy) : liftAll.Valid form s.level (fun l => side (l.map (Fm.lift s 0))) where
  nil := rfl
  cons := by
    intro x xs
    simp only [liftAll,clock_code,List.map_cons,side,pack]
    congr 2
    exact lift_ok (by simp only [clock_code]) (constEq _ _) (by simp only [clock_code])
theorem size_ok : size.Valid form 0 List.length where
  nil := rfl
  cons := by intro x xs; simp only [size,clock_code,List.length_cons]

def wfSeq (c x : E) := andB (allWf.read (left x) c) (allWf.read (right x) c)
def liftSeq (s x : E) := pair (liftAll.read (left x) s) (liftAll.read (right x) s)
def insert (i a l : E) := update (inc a) i l

variable {c s x : E} {d : Ctx} {t : SortTy} {q : Seq} {z : Nat}
theorem wfSeq_ok (h : unary c z = context d) (e : unary x z = sequent q) :
    unary (wfSeq c x) z = bit (q.wf d) :=
  andB_ok ((allWf_ok d).spec (by simp only [clock_code,e,sequent]) h)
    ((allWf_ok d).spec (by simp only [clock_code,e,sequent]) h)

theorem liftSeq_ok (h : unary s z = t.level) (e : unary x z = sequent q) :
    unary (liftSeq s x) z = sequent (q.lift t 0) := by
  rw [liftSeq,Aperture.Code.pairEq]
  rw [(liftAll_ok t).spec (l:=q.ant) (by simp only [clock_code,e,sequent]) h,
      (liftAll_ok t).spec (l:=q.suc) (by simp only [clock_code,e,sequent]) h]
  rfl

theorem noneIff (i : Nat) (a : Fm) (l : List Fm) : insertAt? i a l = none ↔ l.length < i := by
  induction i generalizing l with
  | zero => simp [insertAt?]
  | succ i ih =>
    cases l with
    | nil => simp [insertAt?]
    | cons x xs => simp [insertAt?,ih]

def placeAt (i y l : E) (f : E → E) :=
  ltIf (size.read l (constant 0)) i (constant 0) (f (insert i y l))

theorem place_ok {i y l : E} {a : Fm} {k : Nat} {xs : List Fm}
    {f : E → E} {res : List Fm → Nat}
    (j : unary i z = k) (e : unary y z = form a) (u : unary l z = side xs)
    (h : ∀ x r, unary x z = side r → unary (f x) z = res r) :
    unary (placeAt i y l f) z = ((insertAt? k a xs).map res).getD 0 := by
  rw [placeAt,Aperture.Code.ltEq,size_ok.spec u (constEq 0 z),j]
  cases p : insertAt? k a xs with
  | none => rw [ite_eq_left ((noneIff _ _ _).mp p),constEq];rfl
  | some r =>
    have n : ¬xs.length < k := by rw [← noneIff k a xs,p];simp
    rw [ite_eq_right n]
    apply h _ r
    rw [insert,updateSpec (by rw [Aperture.Code.incEq,e]) j u,insertAux form k p]
    rfl
#print axioms wfSeq_ok
#print axioms liftSeq_ok
#print axioms place_ok
end DescentReview.Q
