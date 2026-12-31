import ParameterFreeReadersCoding.BuchholzWordCode
import PRALogic.ModelAutomation.PackedCourse

/-! Arbitrary-model arithmetic equations for the literal conventional
Buchholz term coding and comparison programs. -/
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.PRAModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

omit [Ops M] [Model M] in
private theorem push0 {n : Nat} (x : M) (v : Fin n→M) : push x v 0=x := rfl
omit [Ops M] [Model M] in
private theorem push1 {n : Nat} (x y : M) (v : Fin n→M) : push x (push y v) 1=y := rfl

def node (i a t : M) := S (pairN i (pairN a t))

theorem bodyHeadLT (i j a b t u w : M) (h : i <ₚ j) :
    at2 compareBody (pairN (node i a t) (node j b u)) w = Aperture.PRA.O := by
  unfold at2 compareBody
  simp only [chooseE,oneE,fE,gE,Equations.proj,push0,fstPair,sndPair,node,condS]
  rw [ltIfYes]
  · simp only [incE,Equations.zero,Aperture.PRA.O]
  · simpa only [oneE,fE,gE,Equations.proj,push0,push1,predE,fstPair,sndPair,predS,node] using h

theorem bodyHeadGT (i j a b t u w : M) (h : j <ₚ i) :
    at2 compareBody (pairN (node i a t) (node j b u)) w = Z := by
  unfold at2 compareBody
  simp only [chooseE,oneE,fE,gE,Equations.proj,push0,fstPair,sndPair,node,condS]
  rw [ltIfNo]
  · rw [eqIfDiff]
    · simp only [Equations.zero]
    · simpa only [oneE,fE,gE,Equations.proj,push0,push1,predE,fstPair,sndPair,predS,node] using (Ne.symm (ltNe h))
  · simpa only [oneE,fE,gE,Equations.proj,push0,push1,predE,fstPair,sndPair,predS,node] using (leTrans (leStep j) h)

theorem compareHeadLT (i j a b t u : M) (h : i <ₚ j) :
    at2 comparePR (node i a t) (node j b u)=Aperture.PRA.O := by
  unfold at2 comparePR
  simp only [twoE,oneE,pairE,Equations.proj,push0,push1]
  exact bodyHeadLT i j a b t u _ h

theorem compareHeadGT (i j a b t u : M) (h : j <ₚ i) :
    at2 comparePR (node i a t) (node j b u)=Z := by
  unfold at2 comparePR
  simp only [twoE,oneE,pairE,Equations.proj,push0,push1]
  exact bodyHeadGT i j a b t u _ h

theorem singletonM (i a : M) : at1 singletonPR (pairN i a)=node i a Z := by
  unfold singletonPR at1
  simp only [incE,pairE,oneE,fE,gE,Equations.proj,push0,fstPair,sndPair,Equations.zero,node]

theorem principalHeadGT (i j a b : M) (h : i <ₚ j) :
    at2 principalComparePR (pairN j b) (pairN i a)=Z := by
  unfold at2 principalComparePR
  simp only [twoE,oneE,Equations.proj,push0,push1,singletonM]
  exact compareHeadGT _ _ _ _ _ _ h

#print axioms compareHeadLT
#print axioms compareHeadGT
#print axioms principalHeadGT
end ParameterFreeReaders.Buchholz.PRAModel
