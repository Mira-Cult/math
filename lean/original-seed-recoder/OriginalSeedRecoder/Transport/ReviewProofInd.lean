import OriginalSeedRecoder.Transport.ReviewFormInd
import OriginalSeedRecoder.Transport.ReviewChildren

/-! Changing-payload induction on raw successful proofs in every PRA model.
    Each parameter update and matrix is backed by one PR term. No structural
    induction principle on a nonstandard proof is postulated. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk
open Exec (eqv eqvHit eqvMiss litInjective)

def inferTerm {c p : M → M} (a : Num c) (b : Num p) :
    Num fun u => infer (c u) (p u) := by
  refine ⟨Q.inferAt a.code b.code,?_⟩
  intro i;rw [at1,inferAt]
  change infer (at1 a.code i) (at1 b.code i) = _
  rw [a.eval,b.eval]

def goodTest {c p : M → M} (a : Num c) (b : Num p) :
    Test fun u => Good (c u) (p u) :=
  (Test.eq (Num.unary Q.normProof b) b).and (Test.ne (inferTerm a b) Num.zero)

def eqvTerm {f g h k : M → M} (a : Num f) (b : Num g) (c : Num h) (d : Num k) :
    Num fun u => eqv (f u) (g u) (h u) (k u) :=
  ((a.subN b).addN (b.subN a)).choose c d

def nextCtx (x c : M) :=
  let y := pushM c (F (F (G x)))
  eqv (F x) (lit 21) y (eqv (F x) (lit 23) y c)

def nextTerm {x c : M → M} (a : Num x) (b : Num c) :
    Num fun u => nextCtx (x u) (c u) :=
  let y := pushTerm b a.snd.fst.fst
  eqvTerm a.fst (Num.num 21) y (eqvTerm a.fst (Num.num 23) y b)

theorem nextCtx_eq (t : Nat) (d p q c : M) :
    nextCtx (nodeN (lit t) d p q) c = childCtx t c d := by
  simp only [nextCtx,nodeN,fstPair,sndPair,childCtx]
  by_cases a : t = 21
  · rw [a,eqvHit _ _ rfl,ite_eq_left (.inl rfl)]
  rw [eqvMiss _ _ (fun h => a (litInjective t 21 h))]
  by_cases b : t = 23
  · rw [b,eqvHit _ _ rfl,ite_eq_left (.inr rfl)]
  rw [eqvMiss _ _ (fun h => b (litInjective t 23 h)),ite_eq_right (not_or.mpr ⟨a,b⟩)]

theorem byProof (P : M → M → M → Prop)
    (test : Test fun u => P (F (G u)) (F u) (G (G u)))
    (L R : M → M → M → M)
    (leftT : Num fun u => L (F (G u)) (F u) (G (G u)))
    (rightT : Num fun u => R (F (G u)) (F u) (G (G u)))
    (step : ∀ (t : Nat) (c d p q e : M), 1 ≤ t → t ≤ 29 → Good c (nodeN (lit t) d p q) →
      (3 ≤ t ∧ t < 24 → P (childCtx t c d) p (L c (nodeN (lit t) d p q) e)) →
      (Walk.Binary t → P c q (R c (nodeN (lit t) d p q) e)) →
      P c (nodeN (lit t) d p q) e)
    (c p e : M) : Good c p → P c p e := by
  let v := (Num.arg (M:=M))
  let f := v.fst
  let a := v.snd.fst
  let condTest := (goodTest a f).imp test
  let l := f.snd.snd.fst.pairCode ((nextTerm f a).pairCode leftT)
  let r := f.snd.snd.snd.pairCode (a.pairCode rightT)
  have all : ∀ u : M, at1 condTest.code u = O := by
    apply treeInduction first _ [l.code,r.code]
    intro u ih
    rw [condTest.eval]
    intro ok
    obtain ⟨t,d,x,y,lo,hi,h⟩ := decomp _ ok.1
    rw [h] at ok ⊢
    have b := nested lo d x y
    refine step t _ d x y _ lo hi ok ?_ ?_
    · intro ar
      have k := ih _ (show l.code ∈ [l.code,r.code] by simp)
      rw [l.eval,fE,fE,fstPair,condTest.eval,fstPair,sndPair,fstPair,sndPair,h,nextCtx_eq] at k
      simp only [nodeN,sndPair,fstPair] at k
      exact k b.1 (leftGood ar ok)
    · intro ar
      have k := ih _ (show r.code ∈ [l.code,r.code] by simp)
      rw [r.eval,fE,fE,fstPair,condTest.eval,fstPair,sndPair,fstPair,sndPair,h] at k
      simp only [nodeN,sndPair] at k
      exact k b.2 (rightGood ar ok)
  have out := (condTest.eval _).mp (all (pairN p (pairN c e)))
  rw [fstPair,sndPair,fstPair,sndPair] at out
  exact out

#print axioms byProof
end Aperture.PRA.Finite.Checker
