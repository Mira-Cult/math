import OriginalSeedRecoder.Transport.ReviewSub
import OriginalSeedRecoder.Transport.ReviewCanonNum
import StockProvability.Numerals

/-! Canonical source formula instantiation at an arbitrary internal
numeral. Needed for proof printers that do not assume an internal
proof code is a standard external syntax tree. -/
namespace StockProvability.CanonicalInstantiation
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Finite Aperture.PRA.Finite.Checker Aperture.PRA.Finite.Printer
open Aperture.Graded.PrimitiveDescent DescentReview
open StockProvability.Numerals
open Exec (eqvHit eqvMiss small large ltLit leOrLt)
variable {M : Type} [Ops M] [Model M]

def canNum {f : M → M} (a : Num f) : Test fun u => normN (f u)=f u :=
  Test.eq (Num.unary Q.normNum a) a

def subNTest : Test (M:=M) fun u =>
    normN (F u)=F u → normN (G (G u))=G (G u) →
    normN (nSub (F (G u)) (G (G u)) (F u))=nSub (F (G u)) (G (G u)) (F u) :=
  let x := (Num.arg (M:=M)).fst
  let k := Num.arg.snd.fst
  let w := Num.arg.snd.snd
  (canNum x).imp ((canNum w).imp (canNum (numTerm Q.substN (k.pairCode w) x)))

theorem normSubNumeral (x k w : M) (hx : normN x=x) (hw : normN w=w) :
    normN (nSub k w x)=nSub k w x := by
  have j := byNumber (fun a e : M => normN a=a → normN (G e)=G e →
    normN (nSub (F e) (G e) a)=nSub (F e) (G e) a) subNTest
    (by
      intro i e _ h
      rw [subVar]
      by_cases eq : i=F e
      · rw [eqvHit _ _ eq]; exact h
      · rw [eqvMiss _ _ eq]
        rcases leOrLt i (F e) with b|b
        · rw [large b]
          rw [show (Z:M)=lit 0 from rfl,numShape (j:=0) (by decide)]
          rfl
        · rw [small b]
          rw [show (Z:M)=lit 0 from rfl,numShape (j:=0) (by decide)]
          rfl)
    (by intro d e h _; rw [subZeroN]; exact h)
    (by
      intro d e ih h hd
      rw [numShape (j:=2) (by decide),Checker.pairEq] at h
      rw [subSucc,numShape (j:=2) (by decide)]
      exact congrArg (pairN (lit 2)) (ih h.2 hd))
    (by
      intro t d e ht l r h he
      obtain ⟨s,hs,te⟩ := numTag _ _ h
      have hb : 2<s := by
        by_cases h : 2<s
        · exact h
        · exact False.elim (ltNe (leTrans ht (te ▸ leLiteral (Nat.le_of_not_gt h))) rfl)
      have cases : s=3 ∨ s=4 := by omega
      rcases cases with rfl|rfl
      all_goals
        subst t
        rw [←pair_decode d] at h ⊢
        rw [subOp ht]
        simp only [numShape (show 3≤4 by decide),numShape (show 4≤4 by decide),
          NumData,Checker.pairEq,fstPair,sndPair,true_and] at h ⊢
        exact ⟨l h.1 he,r h.2 he⟩)
    x (pairN k w)
  rw [fstPair,sndPair] at j
  exact j hx hw

theorem termLiftQuote (s k n : M) :
    termLift s k (pairN Z (quote n))=pairN Z (quote n) := by
  unfold termLift
  rw [fstPair,sndPair,condZ]
  by_cases h : s=Z
  · rw [h,condZ,quoteLift]
  · rw [condNZ h]

theorem normSubTerm (k n x : M) (hx : normT x=x) :
    normT (termSub Z k (pairN Z (quote n)) x)=termSub Z k (pairN Z (quote n)) x := by
  rw [←pair_decode x] at hx ⊢
  unfold termSub
  rw [fstPair,sndPair]
  by_cases h : F x=Z
  · rw [h,condZ,condZ,fstPair,sndPair,condZ,normTermM,condZ]
    rw [h,normTermM,condZ,Checker.pairEq] at hx
    exact congrArg (pairN Z) (normSubNumeral _ _ _ hx.2 (quoteCanonical n))
  · rw [condNZ h,eqvMiss _ _ (Ne.symm h)]
    exact hx

#print axioms normSubNumeral
#print axioms normSubTerm
end StockProvability.CanonicalInstantiation
