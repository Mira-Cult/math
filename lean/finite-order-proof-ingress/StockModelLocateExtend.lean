import StockModelPathAppend
import StockSponsorOriginalImage
import StockModelInferTableAt

/-! Exact model evaluation of the original root path iterator. Extending
an authored path by one arm reads precisely one further original child. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelLocateExtend
open Bridge Code
open StockModelPathAppend (snoc len value len_snoc prior_value end_value)
open StockModelInferTableAt (at_three)
open StockRawAppend (value_model)
open StockWordFields (nth field_model)
open StockSponsorSourceLocate (locatePR walkLoop walkStep child)
open StockSponsorSourceLocateInit (locateWith)
open StockIndexedSourcePRRoofSeed (seedRoofPR)
variable {M : Type} [Ops M] [Model M]

def start (cfg : M) := S (pairN (nth cfg 1)
  (pairN (nth cfg 0) (pairN Z (at1 seedRoofPR cfg))))

def walk (n w p : M) := at3 walkLoop n w p

theorem step (n w p : M) : walk (S n) w p = at2 child (walk n w p) (value n p) := by
  unfold walk at3 walkLoop
  rw [Equations.recS,at_three,Equations.proj,Equations.proj,Equations.proj]
  unfold walkStep at3
  rw [twoE,Equations.proj,value_model,Equations.proj,Equations.proj]
  rfl

theorem prior (n w p a : M) (fits : n ≤ₚ len p) :
    walk n w (snoc p a) = walk n w p := by
  refine Model.induction (fun j => j ≤ₚ len p → walk j w (snoc p a) = walk j w p) ?_ ?_ ?_ n fits
  · unfold walk at3 snoc StockRawAppend.app StockRawAppend.table StockRawAppend.flow run len LEq
    pra_matrix
  · intro _
    unfold walk at3 walkLoop
    rw [Equations.recZ,Equations.recZ,Equations.proj,Equations.proj]
    rfl
  · intro j h okay
    rw [step,step,prior_value _ _ _ okay,h (leTrans (leStep _) okay)]

theorem locate (cfg p : M) : at2 locatePR cfg p = walk (len p) (start cfg) p := by
  unfold at2 locatePR locateWith
  simp only [at_three,oneE,incE,pairE,field_model,Equations.proj,Equations.zero] <;> rfl

theorem next (cfg p a : M) :
    at2 locatePR cfg (snoc p a) = at2 child (at2 locatePR cfg p) a := by
  rw [locate,locate,len_snoc,step,prior _ _ _ _ (leR _),end_value]

#print axioms next
end Aperture.PRA.StockModelLocateExtend
