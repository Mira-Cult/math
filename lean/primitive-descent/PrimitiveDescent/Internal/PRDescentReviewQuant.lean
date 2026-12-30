import PrimitiveDescent.Internal.PRDescentReviewBinary

/-! Both witness rules check capture-avoiding substitution. Both eigenrules
    check the entire lifted side sequent, not just its length or its head. -/
namespace DescentReview.Q
open Z3Source Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Code (E unary left right pair constant inc eqIf ltIf chooseZero one two pred
  hd tl sub add entry consCode iterate loop runTwo runIterate constEq)

open Aperture.Code (bit)
def witnesses (c s a w : E) := andB (andB (allowed c s) (wf (push c s) a)) (has c s w)
def eigen (c s a r : E) := andB (andB (allowed c s) (wf (push c s) a)) (wfSeq c r)

def allL (c s a w x : E) :=
  let u := ant x
  g (witnesses c s a w) (g x (g u (same (hd u) (subst s fail w a)
    (yes (consCode (binaryFm 7 s a) (tl u)) (suc x)))))
def exR (c s a w x : E) :=
  let u := suc x
  g (witnesses c s a w) (g x (g u (same (hd u) (subst s fail w a)
    (yes (ant x) (consCode (binaryFm 8 s a) (tl u))))))
def allR (c s a r x : E) :=
  let l := liftSeq s r
  let expect := yes (left l) (consCode a (right l))
  g (eigen c s a r) (same x expect (yes (left r) (consCode (binaryFm 7 s a) (right r))))
def exL (c s a r x : E) :=
  let l := liftSeq s r
  let expect := yes (consCode a (left l)) (right l)
  g (eigen c s a r) (same x expect (yes (consCode (binaryFm 8 s a) (left r)) (right r)))

variable {c s a w r x : E} {z : Nat} {k : Ctx} {b : Fm} {p : Pf} {t : SortTy} {v : Tm} {q : Seq}
theorem witnesses_ok (h : unary c z = context k) (m : unary s z = t.level)
    (f : unary a z = form b) (e : unary w z = term v) :
    unary (witnesses c s a w) z = bit (k.allows t && b.wf (k.push t) && v.has k t) :=
  andB_ok (andB_ok (allowed_ok h m) (wf_ok (push_ok h m) f)) (has_ok h m e)
theorem eigen_ok (h : unary c z = context k) (m : unary s z = t.level)
    (f : unary a z = form b) (e : unary r z = sequent q) :
    unary (eigen c s a r) z = bit (k.allows t && b.wf (k.push t) && q.wf k) :=
  andB_ok (andB_ok (allowed_ok h m) (wf_ok (push_ok h m) f)) (wfSeq_ok h e)

theorem allL_ok (h : unary c z = context k) (m : unary s z = t.level)
    (f : unary a z = form b) (e : unary w z = term v) (u : unary x z = ans (infer k p)) :
    unary (allL c s a w x) z = ans (infer k (.allL t b v p)) := by
  rw [allL,if_ok (witnesses_ok h m f e),infer,ans_if]
  rcases i : infer k p with _ | ⟨_|⟨d,l⟩,y⟩
  all_goals rw [i] at u
  all_goals simp only [clock_code,u,ant,suc,ans_none,ans_some,ans_ite,seqPair,sideCons,sideNil,
    ite_true,Nat.succ_ne_zero,ite_false,binaryFm,form,m,f,subst_ok m (stop z) e f,sameForm]

theorem exR_ok (h : unary c z = context k) (m : unary s z = t.level)
    (f : unary a z = form b) (e : unary w z = term v) (u : unary x z = ans (infer k p)) :
    unary (exR c s a w x) z = ans (infer k (.exR t b v p)) := by
  rw [exR,if_ok (witnesses_ok h m f e),infer,ans_if]
  rcases i : infer k p with _ | ⟨y,_|⟨d,l⟩⟩
  all_goals rw [i] at u
  all_goals simp only [clock_code,u,ant,suc,ans_none,ans_some,ans_ite,seqPair,sideCons,sideNil,
    ite_true,Nat.succ_ne_zero,ite_false,binaryFm,form,m,f,subst_ok m (stop z) e f,sameForm]

theorem allR_ok (h : unary c z = context k) (m : unary s z = t.level)
    (f : unary a z = form b) (e : unary r z = sequent q)
    (u : unary x z = ans (infer (k.push t) p)) :
    unary (allR c s a r x) z = ans (infer k (.allR t b q p)) := by
  let l := q.lift t 0
  have exactSeq : unary (yes (left (liftSeq s r)) (consCode a (right (liftSeq s r)))) z =
      sequent ⟨l.ant,b::l.suc⟩ + 1 := by
    simp only [clock_code,liftSeq_ok m e,f,seqPair,sideCons,l]
  rw [allR,if_ok (eigen_ok h m f e),infer,ans_if,same_ok,exactSeq]
  cases i : infer (k.push t) p <;> rw [i] at u
  all_goals simp only [u,ans_none,ans_some,ans_ite,Nat.zero_ne_add_one,ite_false,Nat.succ.injEq,sameSeq,l]
  simp only [clock_code,e,m,f,binaryFm,seqPair,sideCons,form]

theorem exL_ok (h : unary c z = context k) (m : unary s z = t.level)
    (f : unary a z = form b) (e : unary r z = sequent q)
    (u : unary x z = ans (infer (k.push t) p)) :
    unary (exL c s a r x) z = ans (infer k (.exL t b q p)) := by
  let l := q.lift t 0
  have exactSeq : unary (yes (consCode a (left (liftSeq s r))) (right (liftSeq s r))) z =
      sequent ⟨b::l.ant,l.suc⟩ + 1 := by
    simp only [clock_code,liftSeq_ok m e,f,seqPair,sideCons,l]
  rw [exL,if_ok (eigen_ok h m f e),infer,ans_if,same_ok,exactSeq]
  cases i : infer (k.push t) p <;> rw [i] at u
  all_goals simp only [u,ans_none,ans_some,ans_ite,Nat.zero_ne_add_one,ite_false,Nat.succ.injEq,sameSeq,l]
  simp only [clock_code,e,m,f,binaryFm,seqPair,sideCons,form]
#print axioms allL_ok
#print axioms exL_ok
end DescentReview.Q
