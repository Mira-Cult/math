import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinFoldOrder

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Model
open Aperture Bridge Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

def readoutCompareBelow : PR 2 :=
  let b:=one second (.proj 1)
  let m:=one first (.proj 1)
  two rawLess (two readoutProgram (.proj 0) b) (two readoutProgram m b)

def readoutMonotoneCheck : PR 2 :=
  two (every readoutCompareBelow) (.proj 0) (pair (.proj 0) (.proj 1))

theorem readoutMonotoneCheckIff (m b:M):
    at2 readoutMonotoneCheck m b=O ↔ ∀ j:M,j<ₚm→lessM (readoutM b j) (readoutM b m)=O:=by
  unfold readoutMonotoneCheck at2
  rw [twoE,Equations.proj,pairE,Equations.proj,Equations.proj]
  rw [everyIff]
  constructor <;> intro h j hj <;> have q:=h j hj
  · unfold readoutCompareBelow at2 at q
    rw [twoE,twoE,twoE,oneE,oneE] at q
    simp only [Equations.proj] at q
    change lessM (readoutM (G (pairN m b)) j) (readoutM (G (pairN m b)) (F (pairN m b)))=O at q
    simpa only [sndPair,fstPair] using q
  · unfold readoutCompareBelow at2
    rw [twoE,twoE,twoE,oneE,oneE]
    simp only [Equations.proj]
    change lessM (readoutM (G (pairN m b)) j) (readoutM (G (pairN m b)) (F (pairN m b)))=O
    simpa only [sndPair,fstPair] using q

theorem readoutIncreasing (b n m:M)(large:O<ₚb)(lt:n<ₚm):
    lessM (readoutM b n) (readoutM b m)=O:=by
  have all:∀ x:M,at2 readoutMonotoneCheck x b=O:=by
    apply strongBool readoutMonotoneCheck b
    intro x ih
    apply (readoutMonotoneCheckIff x b).mpr
    intro j hj
    have hp:=prefixLess b j x x large (fun k hk i hi=>
      (readoutMonotoneCheckIff k b).mp (ih k hk) i hi)
    rw [prefixStable _ _ _ large (leTrans (leStep _) hj),prefixStable _ _ _ large (leR _)] at hp
    have xlt:x<ₚpowerM x b:=powerGrowth b x large
    have jlt:j<ₚpowerM x b:=leTrans hj (leTrans (leStep _) xlt)
    rw [remainderSmall _ _ jlt,remainderSmall _ _ xlt] at hp
    exact hp.mpr hj
  exact (readoutMonotoneCheckIff m b).mp (all m) n lt

def readoutValidCheck : PR 2 := one validCode (two readoutProgram (.proj 0) (.proj 1))
theorem readoutValidCheckEq (n b:M):at2 readoutValidCheck n b=validM (readoutM b n):=by
  unfold at2 readoutValidCheck
  rw [oneE,twoE,Equations.proj,Equations.proj];rfl

theorem readoutValid (b n:M)(large:O<ₚb):validM (readoutM b n)=O:=by
  have all:∀ x:M,at2 readoutValidCheck x b=O:=by
    apply strongBool readoutValidCheck b
    intro x ih
    rw [readoutValidCheckEq,readoutEqModel]
    change validM (prefixM b x x)=O
    have p:∀ k:M,k≤ₚx→validM (prefixM b x k)=O:=by
      intro k
      refine Model.induction (fun j=>j≤ₚx→validM (prefixM b x j)=O)
        (by unfold validM prefixM foldDigitM tableM LEq;pra_matrix) ?_ ?_ k
      · intro _;rw [prefixZero];exact validZero
      · intro j h bound
        rw [prefixSucc _ _ _ large]
        apply repeatValid
        · rw [←readoutValidCheckEq];exact ih j bound
        · exact h (leTrans (leStep _) bound)
        · exact prefixHeadBelow b x j _ large (fun i hi=>readoutIncreasing b i j large hi)
    exact p x (leR _)
  rw [←readoutValidCheckEq];exact all n

#print axioms readoutIncreasing
#print axioms readoutValid
end OrdinalProperties.Goodstein.Model
