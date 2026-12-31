import OriginalSeedRecoder.Transport.ReviewStructural
import OriginalSeedRecoder.Transport.ReviewFocus
import OriginalSeedRecoder.Transport.ReviewLists
import StockProvability.LiteralEvaluation

import OriginalSeedRecoder.Transport.ReviewLogical
import StockProvability.ModelTransfer

/-! Internal modus ponens for the exact raw numerical proof checker.
The composed proof is an actual arithmetic-model proof code, not an
external decoded proof tree. -/
namespace StockProvability.ModusPonens
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.Graded.PrimitiveDescent
open Aperture.PRA.Finite.Checker
open StockProvability.LiteralEvaluation
open DescentReview Aperture.PRA.Finite.Printer
open Z3Source (Fm)
open StockProvability.Logic StockProvability.Checker
open StockProvability.ModelTransfer
noncomputable section
variable {M : Type} [Ops M] [Model M]

def sole (f : Fm) : M := consN (lit (Walk.form f)) Z
def emptyLeft (f : Fm) : M := pairN Z (sole f)
def cut (f : Fm) (p q : M) := nodeN (lit 9) (lit (Walk.form f)) p q

theorem cutShape (f : Fm) {p q : M} (a : recognized p) (b : recognized q) :
    recognized (cut f p q) := by
  rw [cut,shape (t:=9) (by decide) (by decide),ite_eq_left (by decide),ite_eq_left (by decide)]
  exact ⟨fixedForm _,a,b⟩

theorem cutInfer (f : Fm) {c p q b : M}
    (w : wfM c (lit (Walk.form f)) ≠ Z)
    (u : infer c p = S (pairN Z (consN (lit (Walk.form f)) b)))
    (v : infer c q = S (pairN (sole f) b)) :
    infer c (cut f p q) = S (pairN Z b) := by
  apply (rule9 ..).mpr
  simp only [u,v,L,R,predS,fstPair,sndPair,sole,headCons,tailCons]
  exact ⟨w,Equations.nz _,Equations.nz _,Equations.nz _,Equations.nz _,trivial,trivial,trivial,trivial,trivial⟩

theorem acceptedAt (g p : E) (f : Fm) (v : Fin 1 → M) :
    eval (Q.accepts g p ⟨[],[f]⟩) v = O ↔
      recognized (eval p v) ∧
      infer (initEnv (S (S (eval g v)))) (eval p v)=S (emptyLeft f) := by
  rw [Q.accepts,eqAccept,incE,StockProvability.LiteralEvaluation.seqTarget,Q.check]
  by_cases h : recognized (eval p v)
  · rw [Q.checkAt,eqIfSame,inferAt,envAt,incE,incE,and_iff_right h]
    · rfl
    · exact (viaN _ _ _).trans h
  · rw [Q.checkAt,eqIfDiff,Q.fail,constE,iff_false_intro h,false_and]
    · exact iff_of_false (fun e => Equations.nz _ e.symm) id
    · rw [viaN];exact h

def appendRight (f : Fm) (p : M) : M :=
  nodeN (lit 8) O (nodeN (lit 4) (lit (Walk.form f)) p Z) Z

theorem appendShape (f : Fm) {p : M} (h : recognized p) : recognized (appendRight f p) := by
  rw [appendRight,(shape (t:=8) (by decide) (by decide)),ite_eq_left (by decide),ite_eq_right (by decide)]
  refine ⟨rfl,?_,rfl⟩
  rw [shape (t:=4) (by decide) (by decide),ite_eq_left (by decide),ite_eq_right (by decide)]
  exact ⟨fixedForm _,h,rfl⟩

theorem appendInfer (a b : Fm) {c p : M} (w : wfM c (lit (Walk.form b)) ≠ Z)
    (h : infer c p=S (emptyLeft a)) :
    infer c (appendRight b p) = S (pairN Z (consN (lit (Walk.form a)) (sole b))) := by
  have e : infer c (nodeN (lit 4) (lit (Walk.form b)) p Z) =
      S (pairN Z (consN (lit (Walk.form b)) (sole a))) := by
    apply (rule4 ..).mpr
    simp only [h,emptyLeft,L,R,predS,fstPair,sndPair]
    exact ⟨w,Equations.nz _,trivial⟩
  apply (rule8 ..).mpr
  simp only [e,L,R,predS,fstPair,sndPair,headCons,tailCons,sole,countCons,countNil]
  refine ⟨Equations.nz _,Equations.nz _,leR _,?_⟩
  rw [insertM,O,updateS,updateZ,Aperture.PRA.Finite.Checker.base,condS,predS]

def init (b : Fm) : M := nodeN (lit 1) (lit (Walk.form b)) Z Z

theorem initShape (b : Fm) : recognized (init b : M) := by
  rw [init,shape (t:=1) (by decide) (by decide),ite_eq_right (by decide),ite_eq_right (by decide)]
  exact ⟨fixedForm _,rfl,rfl⟩

theorem initInfer (b : Fm) (c : M) (w : wfM c (lit (Walk.form b))≠Z) :
    infer c (init b)=S (pairN (sole b) (sole b)) := by
  exact (rule1 ..).mpr ⟨w,rfl⟩

def impLeft (p q : M) := nodeN (lit 12) Z p q

theorem impShape {p q : M} (hp : recognized p) (hq : recognized q) :
    recognized (impLeft p q) := by
  rw [impLeft,shape (t:=12) (by decide) (by decide),ite_eq_left (by decide),ite_eq_left (by decide)]
  exact ⟨rfl,hp,hq⟩

theorem litImp (a b : Fm) :
    bin 4 (lit (Walk.form a) : M) (lit (Walk.form b)) = lit (Walk.form (.imp a b)) := by
  simp only [bin,Walk.form,litPair]

theorem impInfer (a b : Fm) {c p q : M}
    (hp : infer c p = S (pairN Z (consN (lit (Walk.form a)) (sole b))))
    (hq : infer c q = S (pairN (sole b) (sole b))) :
    infer c (impLeft p q)=S (pairN (sole (.imp a b)) (sole b)) := by
  apply (rule12 ..).mpr
  simp only [hp,hq,L,R,predS,fstPair,sndPair,sole,headCons,tailCons,litImp]
  exact ⟨Equations.nz _,Equations.nz _,Equations.nz _,Equations.nz _,trivial,trivial,trivial⟩

theorem wfClosed (g : Nat) (a : Sentence (g+2)) :
    wfM (initEnv (lit (g+2) : M)) (lit (Walk.form a.form)) ≠ Z := by
  let e := Q.wf (Q.emptyCtx (constant (g+2))) (Q.fLit a.form)
  have h : unary e 0=1 := by
    rw [Q.wf_ok (Q.emptyCtx_ok _ _ |>.trans (by rw [constEq]))
      (Q.fLit_ok _ _),a.closed]
    rfl
  have k := unaryLiteral (M:=M) e 0
  rw [h] at k
  unfold e at1 at k
  rw [wfE,envAt,constE,fLitE] at k
  rw [k]
  exact Equations.nz _

theorem accepted (g : Nat) (a : Sentence (g+2)) (p : M) :
    at1 (checker g a) p=O ↔ recognized p ∧
      infer (initEnv (lit (g+2))) p=S (emptyLeft a.form) := by
  unfold at1 checker
  rw [acceptedAt,constE]
  simp only [Walk.arg,Equations.proj]
  rfl

theorem modelMP (g : Nat) (a b : Sentence (g+2)) (p q : M)
    (hp : at1 (checker g (implies a b)) p=O)
    (hq : at1 (checker g a) q=O) : ∃ r : M, at1 (checker g b) r=O := by
  let c := initEnv (lit (g+2) : M)
  obtain ⟨rp,ip⟩ := (accepted _ _ _).mp hp
  obtain ⟨rq,iq⟩ := (accepted _ _ _).mp hq
  have wb := wfClosed (M:=M) g b
  have wab := wfClosed (M:=M) g (implies a b)
  let v := impLeft (appendRight b.form q) (init b.form)
  let r := cut (.imp a.form b.form) (appendRight b.form p) v
  have vr : recognized v := impShape (appendShape _ rq) (initShape _)
  have vi : infer c v=S (pairN (sole (.imp a.form b.form)) (sole b.form)) :=
    impInfer _ _ (appendInfer _ _ wb iq) (initInfer _ _ wb)
  refine ⟨r,(accepted _ _ _).mpr ⟨cutShape _ (appendShape _ rp) vr,?_⟩⟩
  exact cutInfer _ wab (appendInfer _ _ wb ip) vi

theorem mpLaw (g : Nat) : MPCheckerLaw g := by
  intro a b B p q hp hq
  exact modelMP g a b p q hp hq

#print axioms modelMP
#print axioms mpLaw
end
end StockProvability.ModusPonens
