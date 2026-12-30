import OriginalSeedRecoder.Transport.PortStandard
import OriginalSeedRecoder.Transport.ReviewStructural
import OriginalSeedRecoder.Transport.ReviewFocus
import OriginalSeedRecoder.Transport.ReviewLists

/-! The literal raw-proof adapter. A single input can be arbitrary in the arithmetic model. No bound on its grade or code is assumed. -/
namespace Aperture.PRA.Finite.Checker.Adapter
open Aperture.Bridge Aperture.Code Aperture.Graded.PrimitiveDescent
open DescentReview Printer
variable {M : Type} [Ops M] [Model M]

def sole (f : Z3Source.Fm) : M := consN (lit (Walk.form f)) Z
def emptyLeft (f : Z3Source.Fm) : M := pairN Z (sole f)

def route (p : M) :=
  nodeN (lit 8) O (nodeN (lit 4) (lit (Walk.form oz)) p Z) Z

def cut (f : Z3Source.Fm) (p q : M) :=
  nodeN (lit 9) (lit (Walk.form f)) p q

def filled (p : M) :=
  cut oz (cut zo (route p) (lit (Walk.proof turn))) (lit (Walk.proof deny))

theorem closeAt (x : M) : at1 Raw.close x = pairN (F x) (filled (G x)) := by
  simp only [at1,Raw.close,Raw.fill,pLitE,litNode,Q.fail,pra_eval]
  rfl

theorem routeShape {p : M} (h : recognized p) : recognized (route p) := by
  rw [route,(shape (t:=8) (by decide) (by decide)), ite_eq_left (by decide), ite_eq_right (by decide)]
  refine ⟨rfl,?_,rfl⟩
  rw [shape (t:=4) (by decide) (by decide), ite_eq_left (by decide), ite_eq_right (by decide)]
  exact ⟨fixedForm _,h,rfl⟩

theorem cutShape (f : Z3Source.Fm) {p q : M} (a : recognized p) (b : recognized q) :
    recognized (cut f p q) := by
  rw [cut,shape (t:=9) (by decide) (by decide),ite_eq_left (by decide),ite_eq_left (by decide)]
  exact ⟨fixedForm _,a,b⟩

theorem filledShape {p : M} (h : recognized p) : recognized (filled p) :=
  cutShape oz (cutShape zo (routeShape h) (fixedShape _)) (fixedShape _)

theorem seqAt (g p : E) (s : Z3Source.Seq) (v : Fin 1 → M) :
    eval (Q.accepts g p s) v = O ↔
      recognized (eval p v) ∧
      infer (initEnv (S (S (eval g v)))) (eval p v) = S (lit (Walk.sequent s)) := by
  rw [Q.accepts,eqAccept,incE,seqLitE,Q.check]
  by_cases h : recognized (eval p v)
  · rw [Q.checkAt,eqIfSame,inferAt,envAt,incE,incE,and_iff_right h]
    exact (viaN _ _ _).trans h
  · rw [Q.checkAt,eqIfDiff,Q.fail,constE,iff_false_intro h,false_and]
    · exact iff_of_false (fun e => Equations.nz _ e.symm) id
    · rw [viaN];exact h

theorem acceptedAt (g p : E) (f : Z3Source.Fm) (v : Fin 1 → M) :
    eval (Q.accepts g p ⟨[],[f]⟩) v = O ↔
      recognized (eval p v) ∧
      infer (initEnv (S (S (eval g v)))) (eval p v) = S (emptyLeft f) := by
  have eq : lit (Walk.sequent ⟨[],[f]⟩) = (emptyLeft f : M) := by
    change lit (Batch.encode 0 (Batch.encode (Walk.form f) 0 + 1)) = _
    rw [litPair, lit, lit, litPair];rfl
  rw [seqAt,eq]

theorem check01 (x : M) :
    at1 (Q.uniformFor ⟨[],[zo]⟩) x = O ↔
      recognized (G x) ∧ infer (initEnv (S (S (F x)))) (G x) = S (emptyLeft zo) := by
  rw [at1,Q.uniformFor,acceptedAt]
  simp only [pra_eval]


theorem routeInfer {c p : M} (w : wfM c (lit (Walk.form oz)) ≠ Z)
    (h : infer c p = S (emptyLeft zo)) :
    infer c (route p) = S (pairN Z (consN (lit (Walk.form zo)) (sole oz))) := by
  have e : infer c (nodeN (lit 4) (lit (Walk.form oz)) p Z) =
      S (pairN Z (consN (lit (Walk.form oz)) (sole zo))) := by
    apply (rule4 ..).mpr
    simp only [h,emptyLeft,L,R,predS,fstPair,sndPair]
    exact ⟨w,Equations.nz _,trivial⟩
  apply (rule8 ..).mpr
  simp only [e,L,R,predS,fstPair,sndPair,headCons,tailCons,sole,countCons,countNil]
  refine ⟨Equations.nz _,Equations.nz _,leR _,?_⟩
  rw [insertM,O,updateS,updateZ,base,condS,predS]

theorem cutInfer (f : Z3Source.Fm) {c p q b : M}
    (w : wfM c (lit (Walk.form f)) ≠ Z)
    (u : infer c p = S (pairN Z (consN (lit (Walk.form f)) b)))
    (v : infer c q = S (pairN (sole f) b)) :
    infer c (cut f p q) = S (pairN Z b) := by
  apply (rule9 ..).mpr
  simp only [u,v,L,R,predS,fstPair,sndPair,sole,headCons,tailCons]
  exact ⟨w,Equations.nz _,Equations.nz _,Equations.nz _,Equations.nz _,trivial,trivial,trivial,trivial,trivial⟩

theorem closeInfer {c p : M}
    (a : wfM c (lit (Walk.form zo)) ≠ Z) (b : wfM c (lit (Walk.form oz)) ≠ Z)
    (t : infer c (lit (Walk.proof turn)) = S (pairN (sole zo) (sole oz)))
    (d : infer c (lit (Walk.proof deny)) = S (pairN (sole oz) Z))
    (h : infer c p = S (emptyLeft zo)) :
    infer c (filled p) = O := by
  have u := cutInfer zo a (routeInfer b h) t
  have e := cutInfer oz b u d
  rw [zeroPair] at e
  exact e

#print axioms closeInfer
#print axioms filledShape
#print axioms check01
end Aperture.PRA.Finite.Checker.Adapter
