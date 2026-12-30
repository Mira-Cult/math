import PrimitiveDescent.Internal.PRDescentReviewStructural

/-! All seven unary propositional inferences. -/
namespace DescentReview.Q
open Z3Source Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Code (E unary left right pair constant inc eqIf ltIf chooseZero one two pred
  hd tl sub add entry consCode iterate loop runTwo runIterate constEq)

open Aperture.Code (bit)
def binaryFm (n : Nat) (a b : E) := pair (constant n) (pair a b)
def negL (x : E) :=
  let u := suc x
  g x (g u (yes (consCode (pair (constant 3) (hd u)) (ant x)) (tl u)))
def negR (x : E) :=
  let u := ant x
  g x (g u (yes (tl u) (consCode (pair (constant 3) (hd u)) (suc x))))
def impR (x : E) :=
  let u := suc x
  g x (g u (g (ant x) (yes (tl (ant x)) (consCode (binaryFm 4 (hd (ant x)) (hd u)) (tl u)))))
def andL1 (c d x : E) :=
  let u := ant x
  g (wf c d) (g x (g u (yes (consCode (binaryFm 5 (hd u) d) (tl u)) (suc x))))
def andL2 (c d x : E) :=
  let u := ant x
  g (wf c d) (g x (g u (yes (consCode (binaryFm 5 d (hd u)) (tl u)) (suc x))))
def orR1 (c d x : E) :=
  let u := suc x
  g (wf c d) (g x (g u (yes (ant x) (consCode (binaryFm 6 (hd u) d) (tl u)))))
def orR2 (c d x : E) :=
  let u := suc x
  g (wf c d) (g x (g u (yes (ant x) (consCode (binaryFm 6 d (hd u)) (tl u)))))

variable {c d x : E} {z : Nat} {k : Ctx} {a : Fm} {p : Pf}
theorem negL_ok (u : unary x z = ans (infer k p)) :
    unary (negL x) z = ans (infer k (.negL p)) := by
  rw [negL,infer]
  rcases f : infer k p with _ | ⟨q,_|⟨a,r⟩⟩
  all_goals rw [f] at u
  all_goals simp only [clock_code,u,ant,suc,ans,seqPair,sideNil,sideCons,form,
    ite_true,Nat.succ_ne_zero,ite_false]

theorem negR_ok (u : unary x z = ans (infer k p)) :
    unary (negR x) z = ans (infer k (.negR p)) := by
  rw [negR,infer]
  rcases f : infer k p with _ | ⟨_|⟨a,r⟩,q⟩
  all_goals rw [f] at u
  all_goals simp only [clock_code,u,ant,suc,ans,seqPair,sideNil,sideCons,form,
    ite_true,Nat.succ_ne_zero,ite_false]

theorem impR_ok (u : unary x z = ans (infer k p)) :
    unary (impR x) z = ans (infer k (.impR p)) := by
  rw [impR,infer]
  rcases f : infer k p with _ | ⟨_|⟨a,r⟩,_|⟨b,t⟩⟩
  all_goals rw [f] at u
  all_goals simp only [clock_code,u,ant,suc,ans,seqPair,sideNil,sideCons,binaryFm,form,
    ite_true,Nat.succ_ne_zero,ite_false]

theorem andL1_ok (h : unary c z = context k) (e : unary d z = form a)
    (u : unary x z = ans (infer k p)) :
    unary (andL1 c d x) z = ans (infer k (.andL1 a p)) := by
  rw [andL1,if_ok (wf_ok h e),infer,ans_if]
  rcases f : infer k p with _ | ⟨_|⟨b,r⟩,q⟩
  all_goals rw [f] at u
  all_goals simp only [clock_code,u,e,ant,suc,ans,seqPair,sideNil,sideCons,binaryFm,form,
    ite_true,Nat.succ_ne_zero,ite_false]

theorem andL2_ok (h : unary c z = context k) (e : unary d z = form a)
    (u : unary x z = ans (infer k p)) :
    unary (andL2 c d x) z = ans (infer k (.andL2 a p)) := by
  rw [andL2,if_ok (wf_ok h e),infer,ans_if]
  rcases f : infer k p with _ | ⟨_|⟨b,r⟩,q⟩
  all_goals rw [f] at u
  all_goals simp only [clock_code,u,e,ant,suc,ans,seqPair,sideNil,sideCons,binaryFm,form,
    ite_true,Nat.succ_ne_zero,ite_false]

theorem orR1_ok (h : unary c z = context k) (e : unary d z = form a)
    (u : unary x z = ans (infer k p)) :
    unary (orR1 c d x) z = ans (infer k (.orR1 a p)) := by
  rw [orR1,if_ok (wf_ok h e),infer,ans_if]
  rcases f : infer k p with _ | ⟨q,_|⟨b,r⟩⟩
  all_goals rw [f] at u
  all_goals simp only [clock_code,u,e,ant,suc,ans,seqPair,sideNil,sideCons,binaryFm,form,
    ite_true,Nat.succ_ne_zero,ite_false]

theorem orR2_ok (h : unary c z = context k) (e : unary d z = form a)
    (u : unary x z = ans (infer k p)) :
    unary (orR2 c d x) z = ans (infer k (.orR2 a p)) := by
  rw [orR2,if_ok (wf_ok h e),infer,ans_if]
  rcases f : infer k p with _ | ⟨q,_|⟨b,r⟩⟩
  all_goals rw [f] at u
  all_goals simp only [clock_code,u,e,ant,suc,ans,seqPair,sideNil,sideCons,binaryFm,form,
    ite_true,Nat.succ_ne_zero,ite_false]
#print axioms impR_ok
#print axioms orR2_ok
end DescentReview.Q
