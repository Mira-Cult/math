import PrimitiveDescent.Internal.PRDescentReviewLogical

/-! Binary connectives and cut, including equality of both residual contexts. -/
namespace DescentReview.Q
open Z3Source Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Code (E unary left right pair constant inc eqIf ltIf chooseZero one two pred
  hd tl sub add entry consCode iterate loop runTwo runIterate constEq)

open Aperture.Code (bit)
def impL (x y : E) :=
  let u := suc x
  let v := ant y
  let out := same (ant x) (tl v) (same (tl u) (suc y) (yes (consCode (binaryFm 4 (hd u) (hd v)) (tl v)) (tl u)))
  g x (g y (g u (g v out)))

def andR (x y : E) :=
  let u := suc x
  let v := suc y
  let out := same (ant x) (ant y) (same (tl u) (tl v) (yes (ant x) (consCode (binaryFm 5 (hd u) (hd v)) (tl u))))
  g x (g y (g u (g v out)))

def orL (x y : E) :=
  let u := ant x
  let v := ant y
  let out := same (tl u) (tl v) (same (suc x) (suc y) (yes (consCode (binaryFm 6 (hd u) (hd v)) (tl u)) (suc x)))
  g x (g y (g u (g v out)))

def cut (c d x y : E) :=
  let u := suc x
  let v := ant y
  let out := same (ant x) (tl v) (same (tl u) (suc y) (yes (tl v) (tl u)))
  let core := same (hd u) d (same (hd v) d out)
  g (wf c d) (g x (g y (g u (g v core))))

theorem ans_none : ans none = 0 := rfl
theorem ans_some (q : Seq) : ans (some q) = sequent q + 1 := rfl
theorem ans_ite (p : Prop) [Decidable p] (a b : Option Seq) :
    ans (if p then a else b) = if p then ans a else ans b := by split <;> rfl

variable {c d x y : E} {z : Nat} {k : Ctx} {m : Fm} {p q : Pf}
theorem impL_ok (u : unary x z = ans (infer k p)) (v : unary y z = ans (infer k q)) :
    unary (impL x y) z = ans (infer k (.impL p q)) := by
  rw [impL,infer]
  rcases i : infer k p with _ | ⟨l,_|⟨a,s⟩⟩
  all_goals rcases j : infer k q with _ | ⟨_|⟨b,r⟩,t⟩
  all_goals rw [i] at u; rw [j] at v
  all_goals simp only [clock_code,u,v,ant,suc,ans_none,ans_some,ans_ite,binaryFm,form,seqPair,sideNil,sideCons,
    ite_true,Nat.succ_ne_zero,ite_false,sameSide,Bool.and_eq_true,decide_eq_true_eq]
  repeat' split
  all_goals first | rfl | grind only

theorem andR_ok (u : unary x z = ans (infer k p)) (v : unary y z = ans (infer k q)) :
    unary (andR x y) z = ans (infer k (.andR p q)) := by
  rw [andR,infer]
  rcases i : infer k p with _ | ⟨l,_|⟨a,s⟩⟩
  all_goals rcases j : infer k q with _ | ⟨r,_|⟨b,t⟩⟩
  all_goals rw [i] at u; rw [j] at v
  all_goals simp only [clock_code,u,v,ant,suc,ans_none,ans_some,ans_ite,binaryFm,form,seqPair,sideNil,sideCons,
    ite_true,Nat.succ_ne_zero,ite_false,sameSide,Bool.and_eq_true,decide_eq_true_eq]
  repeat' split
  all_goals first | rfl | grind only

theorem orL_ok (u : unary x z = ans (infer k p)) (v : unary y z = ans (infer k q)) :
    unary (orL x y) z = ans (infer k (.orL p q)) := by
  rw [orL,infer]
  rcases i : infer k p with _ | ⟨_|⟨a,l⟩,s⟩
  all_goals rcases j : infer k q with _ | ⟨_|⟨b,r⟩,t⟩
  all_goals rw [i] at u; rw [j] at v
  all_goals simp only [clock_code,u,v,ant,suc,ans_none,ans_some,ans_ite,binaryFm,form,seqPair,sideNil,sideCons,
    ite_true,Nat.succ_ne_zero,ite_false,sameSide,Bool.and_eq_true,decide_eq_true_eq]
  repeat' split
  all_goals first | rfl | grind only

theorem cut_ok (h : unary c z = context k) (e : unary d z = form m)
    (u : unary x z = ans (infer k p)) (v : unary y z = ans (infer k q)) :
    unary (cut c d x y) z = ans (infer k (.cut m p q)) := by
  rw [cut,if_ok (wf_ok h e),infer,ans_if]
  rcases i : infer k p with _ | ⟨l,_|⟨a,s⟩⟩
  all_goals rcases j : infer k q with _ | ⟨_|⟨b,r⟩,t⟩
  all_goals rw [i] at u; rw [j] at v
  all_goals simp only [clock_code,u,v,e,ant,suc,ans_none,ans_some,ans_ite,seqPair,sideNil,sideCons,
    ite_true,Nat.succ_ne_zero,ite_false,sameForm,sameSide,Bool.and_eq_true,decide_eq_true_eq]
  repeat' split
  all_goals first | rfl | grind only
#print axioms cut_ok
#print axioms andR_ok
end DescentReview.Q
