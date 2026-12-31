import OriginalSeedRecoder.Transport.ReviewSub
import OriginalSeedRecoder.Transport.ReviewCanonForm
import StockProvability.CanonicalNumeralSub

/-! Canonical source formula instantiation at an arbitrary internal
numeral. Needed for proof printers that do not assume an internal
proof code is a standard external syntax tree. -/
namespace StockProvability.CanonicalInstantiation
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Finite Aperture.PRA.Finite.Checker Aperture.PRA.Finite.Printer
open Aperture.Graded.PrimitiveDescent DescentReview
open StockProvability.Numerals StockProvability.NumeralCode
open Exec (eqvHit eqvMiss small large ltLit leOrLt)
variable {M : Type} [Ops M] [Model M]

def canForm {f : M → M} (a : Num f) : Test fun u => normF (f u)=f u := by
  refine Test.eq ⟨Q.normalized a.code,?_⟩ a
  intro u
  rw [at1,formE]
  exact congrArg normF (a.eval u)

def subFTest : Test (M:=M) fun u =>
    normF (F u)=F u →
    normF (substM Z (F (G u)) (pairN Z (quote (G (G u)))) (F u)) =
      substM Z (F (G u)) (pairN Z (quote (G (G u)))) (F u) :=
  let x := (Num.arg (M:=M)).fst
  let k := Num.arg.snd.fst
  let n := Num.arg.snd.snd
  let w := Num.zero.pairCode (Num.unary numeralCode n)
  (canForm x).imp (canForm (readTerm Q.substF (Num.zero.pairCode (k.pairCode w)) x))

def shift (s e : M) : M := pairN (underM Z (F e) s) (G e)

theorem normSubForm (x k n : M) (hx : normF x=x) :
    normF (substM Z k (pairN Z (quote n)) x)=substM Z k (pairN Z (quote n)) x := by
  have j := byForm
    (fun a e : M => normF a=a →
      normF (substM Z (F e) (pairN Z (quote (G e))) a)=substM Z (F e) (pairN Z (quote (G e))) a)
    subFTest shift
    ((underTerm Num.zero Num.arg.snd.fst Num.arg.fst.snd.fst).pairCode Num.arg.snd.snd)
    ?_ ?_ ?_ ?_ x (pairN k n)
  · rw [fstPair,sndPair] at j
    exact j hx
  · intro t d e ht h
    by_cases te : t=Z
    · rw [te,subFalseM]; exact te ▸ h
    · obtain ⟨s,hs,te'⟩ := formTag _ _ h
      have hpos : 0<s := Nat.pos_of_ne_zero (fun h => by subst s; exact te te')
      have hsmall : s<3 := by
        by_cases h : s<3
        · exact h
        · exact False.elim (ltNe (leTrans ht (te' ▸ leLiteral (Nat.le_of_not_gt h))) rfl)
      have cases : s=1 ∨ s=2 := by omega
      rcases cases with rfl|rfl
      all_goals
        subst t
        obtain ⟨u,a,b,rfl⟩ : ∃ u a b, d=pairN u (pairN a b) :=
          ⟨F d,F (G d),G (G d),by rw [pair_decode,pair_decode]⟩
        rw [subAtomM ht te]
        simp only [formShape (show 1≤8 by decide),formShape (show 2≤8 by decide),
          FormData,Checker.pairEq,fstPair,sndPair,true_and] at h ⊢
        exact ⟨normSubTerm _ _ _ h.1,normSubTerm _ _ _ h.2⟩
  · intro d e ih h
    rw [subNegM]
    simp only [formShape (show 3≤8 by decide),FormData,Checker.pairEq,true_and] at h ⊢
    exact ih h
  · intro t d e lo hi l r h
    obtain ⟨s,hs,te⟩ := formTag _ _ h
    have slo : 3<s := by
      by_cases h : 3<s
      · exact h
      · exact False.elim (ltNe (leTrans lo (te ▸ leLiteral (Nat.le_of_not_gt h))) rfl)
    have shi : s<7 := by
      by_cases h : s<7
      · exact h
      · exact False.elim (ltNe (leTrans hi (te ▸ leLiteral (Nat.le_of_not_gt h))) rfl)
    have cases : s=4 ∨ s=5 ∨ s=6 := by omega
    rcases cases with rfl|rfl|rfl
    all_goals
      subst t
      obtain ⟨a,b,rfl⟩ : ∃ a b, d=pairN a b := ⟨_,_,(pair_decode _).symm⟩
      rw [fstPair] at l; rw [sndPair] at r
      rw [subPairM lo hi]
      simp only [formShape (show 4≤8 by decide),formShape (show 5≤8 by decide),formShape (show 6≤8 by decide),
        FormData,Checker.pairEq,fstPair,sndPair,true_and] at h ⊢
      exact ⟨l h.1,r h.2⟩
  · intro t d e ht ih h
    obtain ⟨s,hs,te⟩ := formTag _ _ h
    have hlo : 7≤s := by
      by_cases h : 7≤s
      · exact h
      · exact False.elim (ltNe (leTrans (ltLit (Nat.lt_of_not_ge h)) (te ▸ ht)) rfl)
    have cases : s=7 ∨ s=8 := by omega
    rcases cases with rfl|rfl
    all_goals
      subst t
      obtain ⟨u,x,rfl⟩ : ∃ u x, d=pairN u x := ⟨_,_,(pair_decode _).symm⟩
      rw [subQuantM ht,termLiftQuote]
      simp only [shift,fstPair,sndPair] at ih
      simp only [formShape (show 7≤8 by decide),formShape (show 8≤8 by decide),FormData,Checker.pairEq,fstPair,sndPair,true_and] at h ⊢
      exact ih h

#print axioms normSubForm
end StockProvability.CanonicalInstantiation
