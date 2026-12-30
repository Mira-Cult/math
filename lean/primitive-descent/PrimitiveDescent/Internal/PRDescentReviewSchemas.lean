import PrimitiveDescent.Internal.PRDescentReviewLiteral
import PrimitiveDescent.Internal.PRDescentReviewQuant

/-! All arithmetic and set-forming axioms, including the full induction,
    comprehension and equality substitution schemata. -/
namespace DescentReview.Q
open Z3Source Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Code (E unary left right pair constant inc eqIf ltIf chooseZero one two pred
  hd tl sub add entry consCode iterate loop runTwo runIterate constEq)

open Aperture.Code (bit)
def onlySuc (f : E) := yes fail (consCode f fail)
def iffFm (a b : E) := binaryFm 5 (binaryFm 4 a b) (binaryFm 4 b a)
def var0 (s : E) := pair s fail
def equal (s t u : E) := binaryFm 1 s (pair t u)
def mem (s i : E) := binaryFm 2 s (pair (var0 s) (pair (inc s) i))

def compFm (s a : E) := binaryFm 8 (inc s)
  (binaryFm 7 s (iffFm (mem s fail) (lift (inc s) fail a)))
def extFm (s : E) :=
  let t := inc s
  binaryFm 7 t (binaryFm 7 t (binaryFm 4
    (binaryFm 7 s (iffFm (mem s (constant 1)) (mem s fail)))
    (equal t (pair t (constant 1)) (pair t fail))))
def indFm (a : E) :=
  let base := subst fail fail (tLit (.num .zero)) a
  let step := subst fail fail (tLit (.num (.succ (.var 0)))) (lift fail (constant 1) a)
  binaryFm 4 base (binaryFm 4 (binaryFm 7 fail (binaryFm 4 a step)) (binaryFm 7 fail a))

def comp (c s a : E) :=
  g (andB (allowed c (inc s)) (wf (push c s) a)) (onlySuc (compFm s a))
def ext (c s : E) := g (allowed c (inc s)) (onlySuc (extFm s))
def ind (c a : E) :=
  g (andB (allowed c fail) (wf (push c fail) a)) (onlySuc (indFm a))
def eqRefl (c s x : E) := g (andB (allowed c s) (has c s x)) (onlySuc (equal s x x))
def eqSubst (c s x y a : E) :=
  let allow := andB (andB (allowed c s) (has c s x)) (has c s y)
  let lhs := consCode (equal s x y) (consCode (subst s fail x a) fail)
  let rhs := consCode (subst s fail y a) fail
  g (andB allow (wf (push c s) a)) (yes lhs rhs)

def paFm (d : E) := menu d (fun i => fLit (Read.getAx i).formula) 5
def pa (c d : E) := g (allowed c fail) (onlySuc (paFm d))

variable {c s a x y d : E} {z : Nat} {k : Ctx} {b : Fm} {t : SortTy}
  {u v : Tm} {w : PAAxiom}

theorem target_ok (m : unary s z = t.level) : unary (inc s) z = t.set.level := by
  simp only [clock_code,m,SortTy.level]

theorem zero_ok (z : Nat) : unary fail z = SortTy.nat.level := stop z

theorem var0_ok (m : unary s z = t.level) : unary (var0 s) z = term (Tm.var0 t) := by
  cases t <;> simp only [var0,clock_code,m,Tm.var0,term,SortTy.level] <;> rfl

theorem compFm_ok (m : unary s z = t.level) (f : unary a z = form b) :
    unary (compFm s a) z = form (compFormula t b) := by
  simp only [compFm,binaryFm,iffFm,mem,clock_code,m,var0_ok m,lift_ok (target_ok m) (stop z) f,
    compFormula,specFormula,Fm.iff,form,term,SortTy.level]
theorem extFm_ok (m : unary s z = t.level) : unary (extFm s) z = form (extFormula t) := by
  simp only [extFm,binaryFm,iffFm,mem,equal,clock_code,m,var0_ok m,
    extFormula,Fm.iff,form,term,SortTy.level]
theorem indFm_ok (f : unary a z = form b) : unary (indFm a) z = form (indFormula b) := by
  have i := lift_ok (zero_ok z) (constEq 1 z) f
  have j := subst_ok (zero_ok z) (stop z) (tLit_ok (.num .zero) z) f
  have l := subst_ok (zero_ok z) (stop z) (tLit_ok (.num (.succ (.var 0))) z) i
  simp only [indFm,binaryFm,clock_code,f,j,l,indFormula,Fm.substSucc,form,SortTy.level]
theorem paFm_ok (e : unary d z = axiomNo w) : unary (paFm d) z = form w.formula := by
  rw [paFm,menuSpec _ e (by cases w <;> decide),fLit_ok,Read.ax_ok]

theorem comp_ok (h : unary c z = context k) (m : unary s z = t.level) (f : unary a z = form b) :
    unary (comp c s a) z = ans (infer k (.comp t b)) := by
  rw [comp,if_ok (andB_ok (allowed_ok h (target_ok m)) (wf_ok (push_ok h m) f)),infer,ans_if]
  simp only [clock_code,onlySuc,compFm_ok m f,ans,seqPair,sideCons,sideNil]
theorem ext_ok (h : unary c z = context k) (m : unary s z = t.level) :
    unary (ext c s) z = ans (infer k (.ext t)) := by
  rw [ext,if_ok (allowed_ok h (target_ok m)),infer,ans_if]
  simp only [clock_code,onlySuc,extFm_ok m,ans,seqPair,sideCons,sideNil]
theorem ind_ok (h : unary c z = context k) (f : unary a z = form b) :
    unary (ind c a) z = ans (infer k (.ind b)) := by
  rw [ind,if_ok (andB_ok (allowed_ok h (zero_ok z)) (wf_ok (push_ok h (zero_ok z)) f)),infer,ans_if]
  simp only [clock_code,onlySuc,indFm_ok f,ans,seqPair,sideCons,sideNil]
theorem eqRefl_ok (h : unary c z = context k) (m : unary s z = t.level) (i : unary x z = term u) :
    unary (eqRefl c s x) z = ans (infer k (.eqRefl t u)) := by
  rw [eqRefl,if_ok (andB_ok (allowed_ok h m) (has_ok h m i)),infer,ans_if]
  simp only [clock_code,onlySuc,equal,binaryFm,m,i,ans,seqPair,sideCons,sideNil,form]
theorem eqSubst_ok (h : unary c z = context k) (m : unary s z = t.level)
    (i : unary x z = term u) (j : unary y z = term v) (f : unary a z = form b) :
    unary (eqSubst c s x y a) z = ans (infer k (.eqSubst t u v b)) := by
  have allow := andB_ok (andB_ok (allowed_ok h m) (has_ok h m i)) (has_ok h m j)
  rw [eqSubst,if_ok (andB_ok allow (wf_ok (push_ok h m) f)),infer,ans_if]
  simp only [clock_code,equal,binaryFm,m,i,j,subst_ok m (stop z) i f,subst_ok m (stop z) j f,
    ans,seqPair,sideCons,sideNil,form]
theorem pa_ok (h : unary c z = context k) (e : unary d z = axiomNo w) :
    unary (pa c d) z = ans (infer k (.pa w)) := by
  rw [pa,if_ok (allowed_ok h (zero_ok z)),infer,ans_if]
  simp only [clock_code,onlySuc,paFm_ok e,ans,seqPair,sideCons,sideNil]

#print axioms comp_ok
#print axioms ext_ok
#print axioms ind_ok
#print axioms eqSubst_ok
#print axioms pa_ok
end DescentReview.Q
