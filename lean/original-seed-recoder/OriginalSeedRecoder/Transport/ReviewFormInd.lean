import OriginalSeedRecoder.Transport.ReviewContext

/-! Quantifier-free induction over coded formulas. A binder changes the
    inherited argument; varying it cannot be justified by induction on a
    formula with the parameter universally quantified in the matrix. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk
open Exec (ltLit leOrLt)

def readTerm (D : Diagram) {f g : M → M} (a : Num f) (x : Num g) :
    Num fun u => readN D (f u) (g u) := by
  refine ⟨D.read a.code x.code,?_⟩
  intro i
  rw [at1,Printer.readE]
  change readN _ (at1 a.code i) (at1 x.code i) = _
  rw [a.eval,x.eval]

def pushTerm {f g : M → M} (c : Num f) (x : Num g) :
    Num fun u => pushM (f u) (g u) := by
  refine ⟨Q.push c.code x.code,?_⟩
  intro i;rw [at1,pushE]
  change pushM (at1 c.code i) (at1 x.code i) = _
  rw [c.eval,x.eval]

theorem smaller {t d : M} (h : lit 3 ≤ₚ t) : d <ₚ pairN t d := by
  have k := strictData (x:=pairN t d)
    (by rw [fstPair];exact leTrans (leLiteral (show 1 ≤ 3 by decide)) h)
  rw [sndPair] at k
  exact k

theorem byForm (p : M → M → Prop)
    (test : Test fun u => p (F u) (G u))
    (shift : M → M → M)
    (term : Num fun u => shift (F (G (F u))) (G u))
    (atom : ∀ t d a, t <ₚ lit 3 → p (pairN t d) a)
    (neg : ∀ d a, p d a → p (pairN (lit 3) d) a)
    (binary : ∀ t d a, lit 3 <ₚ t → t <ₚ lit 7 → p (F d) a → p (G d) a → p (pairN t d) a)
    (quant : ∀ t d a, lit 7 ≤ₚ t → p (G d) (shift (F d) a) → p (pairN t d) a)
    (x a : M) : p x a := by
  let d := (Num.arg (M:=M)).fst.snd
  let n := d.pairCode Num.arg.snd
  let l := d.fst.pairCode Num.arg.snd
  let r := d.snd.pairCode Num.arg.snd
  let b := d.snd.pairCode term
  have all : ∀ v : M, at1 test.code v = O := by
    apply treeInduction first _ [n.code,l.code,r.code,b.code]
    intro v ih
    rw [test.eval]
    have child {f g : M → M} (t : Num fun u => pairN (f u) (g u))
        (hit : t.code ∈ [n.code,l.code,r.code,b.code]) (lt : f v <ₚ F v) : p (f v) (g v) := by
      have h := ih _ hit
      rw [t.eval,fE,fstPair,fE,test.eval,fstPair,sndPair] at h
      exact h lt
    obtain ⟨t,u,e⟩ : ∃ t u, F v = pairN t u := ⟨_,_,(pair_decode _).symm⟩
    rw [e]
    rcases fmCases t with h|h|⟨h,k⟩|⟨h,k⟩
    · exact atom t u _ h
    · subst t
      refine neg _ _ ?_
      have z := child n (by simp) (by rw [e,sndPair];exact smaller (leR _))
      rw [e,sndPair] at z;exact z
    · have z := smaller (d:=u) (leTrans (leStep _) h)
      have w := child l (by simp) (by rw [e,sndPair];exact leTrans (leSucc (fieldL _)) z)
      have j := child r (by simp) (by rw [e,sndPair];exact leTrans (leSucc (fieldR _)) z)
      rw [e,sndPair] at w j
      exact binary _ _ _ h k w j
    · have z := smaller (d:=u) (leTrans (leStep _) h)
      have j := child b (by simp) (by rw [e,sndPair];exact leTrans (leSucc (fieldR _)) z)
      rw [e,sndPair] at j
      exact quant _ _ _ k j
  have out := (test.eval _).mp (all (pairN x a))
  rw [fstPair,sndPair] at out
  exact out
#print axioms byForm
end Aperture.PRA.Finite.Checker
