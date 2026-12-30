import PrimitiveDescent.Internal.PRDescentReviewSide

/-! The checker returns zero for failure, one plus the encoded sequent for success.
    No garbage head or tail can certify an absent premise. -/
namespace DescentReview.Q
open Z3Source Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Code (E unary left right pair constant inc eqIf ltIf chooseZero one two pred
  hd tl sub add entry consCode iterate loop runTwo runIterate constEq)

open Aperture.Code (bit)
def ans : Option Seq → Nat
  | none => 0
  | some q => sequent q + 1
def fail : E := constant 0
def yes (a b : E) := inc (pair a b)
def g (a b : E) := chooseZero a fail b
def same (a b r : E) := eqIf a b r fail
def ant (x : E) := left (one pred x)
def suc (x : E) := right (one pred x)

@[clock_code] theorem stop (z : Nat) : unary fail z = 0 := constEq 0 z
@[clock_code] theorem yes_ok (a b : E) (z : Nat) :
    unary (yes a b) z = encode (unary a z) (unary b z) + 1 := by simp only [yes,clock_code]
@[clock_code] theorem g_ok (a b : E) (z : Nat) :
    unary (g a b) z = if unary a z = 0 then 0 else unary b z := by simp only [g,clock_code]
@[clock_code] theorem same_ok (a b r : E) (z : Nat) :
    unary (same a b r) z = if unary a z = unary b z then unary r z else 0 := by simp only [same,clock_code]
theorem if_ok {a : E} {z : Nat} {v : Bool} (h : unary a z = bit v) (b : E) :
    unary (g a b) z = if v then unary b z else 0 := (cond_ok h b fail).trans (by rw [stop])

theorem seqPair (q : Seq) : sequent q = encode (side q.ant) (side q.suc) := rfl
theorem sideNil : side [] = 0 := rfl
theorem sideCons (x : Fm) (xs : List Fm) :
    side (x::xs) = encode (form x) (side xs) + 1 := rfl
theorem ans_if (b : Bool) (p : Option Seq) : ans (if b then p else none) = if b then ans p else 0 := by
  cases b <;> rfl

def init (c d : E) :=
  let xs := consCode d fail
  g (wf c d) (yes xs xs)
def bottom := yes (consCode fail fail) fail
def wkL (c d x : E) := g (wf c d) (g x (yes (consCode d (ant x)) (suc x)))
def wkR (c d x : E) := g (wf c d) (g x (yes (ant x) (consCode d (suc x))))
def ctrL (x : E) :=
  let u := ant x
  g x (g u (g (tl u) (same (hd u) (hd (tl u)) (yes (tl u) (suc x)))))
def ctrR (x : E) :=
  let u := suc x
  g x (g u (g (tl u) (same (hd u) (hd (tl u)) (yes (ant x) (tl u)))))
def swapL (d x : E) :=
  let u := ant x
  g x (g u (placeAt d (hd u) (tl u) (fun l => yes l (suc x))))
def swapR (d x : E) :=
  let u := suc x
  g x (g u (placeAt d (hd u) (tl u) (fun l => yes (ant x) l)))

variable {c d x : E} {z i : Nat} {k : Ctx} {a : Fm} {p : Pf}
theorem init_ok (h : unary c z = context k) (e : unary d z = form a) :
    unary (init c d) z = ans (infer k (.id a)) := by
  rw [init,if_ok (wf_ok h e),infer,ans_if]
  simp only [clock_code,e,ans,seqPair,sideNil,sideCons]
theorem bottom_ok (z : Nat) (k : Ctx) : unary bottom z = ans (infer k .botL) := by
  simp only [bottom,clock_code,infer,ans,seqPair,sideNil,sideCons,form];rfl
theorem wkL_ok (h : unary c z = context k) (e : unary d z = form a)
    (u : unary x z = ans (infer k p)) :
    unary (wkL c d x) z = ans (infer k (.wkL a p)) := by
  rw [wkL,if_ok (wf_ok h e),infer,ans_if]
  cases f : infer k p <;> rw [f] at u <;> simp only [clock_code,u,e,ant,suc,ans,seqPair,sideCons,ite_true,Nat.succ_ne_zero,ite_false]
theorem wkR_ok (h : unary c z = context k) (e : unary d z = form a)
    (u : unary x z = ans (infer k p)) :
    unary (wkR c d x) z = ans (infer k (.wkR a p)) := by
  rw [wkR,if_ok (wf_ok h e),infer,ans_if]
  cases f : infer k p <;> rw [f] at u <;> simp only [clock_code,u,e,ant,suc,ans,seqPair,sideCons,ite_true,Nat.succ_ne_zero,ite_false]
theorem ctrL_ok (u : unary x z = ans (infer k p)) :
    unary (ctrL x) z = ans (infer k (.ctrL p)) := by
  rw [ctrL,infer]
  rcases f : infer k p with _ | ⟨_|⟨a,_|⟨b,r⟩⟩,t⟩
  all_goals rw [f] at u
  all_goals simp only [clock_code,u,ant,suc,ans,seqPair,sideNil,sideCons,ite_true,Nat.succ_ne_zero,ite_false]
  simp only [sameForm]
  split <;> simp_all only [ans,seqPair,sideCons]
theorem ctrR_ok (u : unary x z = ans (infer k p)) :
    unary (ctrR x) z = ans (infer k (.ctrR p)) := by
  rw [ctrR,infer]
  rcases f : infer k p with _ | ⟨t,_|⟨a,_|⟨b,r⟩⟩⟩
  all_goals rw [f] at u
  all_goals simp only [clock_code,u,ant,suc,ans,seqPair,sideNil,sideCons,ite_true,Nat.succ_ne_zero,ite_false]
  simp only [sameForm]
  split <;> simp_all only [ans,seqPair,sideCons]

theorem ansMap (f : List Fm → Seq) (v : Option (List Fm)) :
    ans (v.map f) = (v.map (fun l => sequent (f l) + 1)).getD 0 := by cases v <;> rfl

theorem swapL_ok (h : unary d z = i) (u : unary x z = ans (infer k p)) :
    unary (swapL d x) z = ans (infer k (.unfocusL i p)) := by
  rw [swapL,infer]
  rcases f : infer k p with _ | ⟨_|⟨a,r⟩,t⟩
  all_goals rw [f] at u
  all_goals simp only [clock_code,u,ant,suc,ans,seqPair,sideNil,sideCons,ite_true,Nat.succ_ne_zero,ite_false]
  change _ = ans (Option.map _ _)
  rw [ansMap]
  apply place_ok h
  · simp only [clock_code,u,ans,seqPair,sideCons]
  · simp only [clock_code,u,ans,seqPair,sideCons]
  · intro y l e
    simp only [clock_code,u,e,ans,seqPair]

theorem swapR_ok (h : unary d z = i) (u : unary x z = ans (infer k p)) :
    unary (swapR d x) z = ans (infer k (.unfocusR i p)) := by
  rw [swapR,infer]
  rcases f : infer k p with _ | ⟨t,_|⟨a,r⟩⟩
  all_goals rw [f] at u
  all_goals simp only [clock_code,u,ant,suc,ans,seqPair,sideNil,sideCons,ite_true,Nat.succ_ne_zero,ite_false]
  change _ = ans (Option.map _ _)
  rw [ansMap]
  apply place_ok h
  · simp only [clock_code,u,ans,seqPair,sideCons]
  · simp only [clock_code,u,ans,seqPair,sideCons]
  · intro y l e
    simp only [clock_code,u,e,ans,seqPair]

#print axioms ctrL_ok
#print axioms swapR_ok
end DescentReview.Q
