import OrdinalAnalysisAdaptersBuchholzPRA436.BuchholzModel
import PRALogic.ModelAutomation.PackedInduction

/-! Exact conventional comparison recursion over arbitrary PRA
models, including both recursive lexicographic cases. -/
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.PRAModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open FiniteTrace.PRCourse
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

omit [Ops M] [Model M] in
private theorem push0 {n : Nat} (x : M) (v : Fin n→M) : push x v 0=x := rfl
omit [Ops M] [Model M] in
private theorem push1 {n : Nat} (x y : M) (v : Fin n→M) : push x (push y v) 1=y := rfl

theorem pairStrict {a b c d : M} (ha : a<ₚ c) (hb : b<ₚ d) : pairN a b<ₚ pairN c d := by
  have hac := leTrans (leStep a) ha
  have hbd := leTrans (leStep b) hb
  have hs : a ⊕ₚ b≤ₚ c ⊕ₚ d :=
    leTrans (leAddRight hac b) (leAddLeft c hbd)
  have ht := triMono hs
  unfold LTh pairN
  rw [← addS]
  exact leTrans (leAddRight ht (S b)) (leAddLeft _ hb)

theorem nodeArgLT (i a t : M) : a<ₚ node i a t :=
  leSucc (leTrans (fstSmall a t) (sndSmall i (pairN a t)))

theorem nodeTailLT (i a t : M) : t<ₚ node i a t :=
  leSucc (leTrans (sndSmall a t) (sndSmall i (pairN a t)))

theorem splitNode (x : M) : x=Z ∨ ∃ i a t,x=node i a t := by
  rcases splitWord x with h|⟨i,z,h⟩
  · exact .inl h
  · refine .inr ⟨i,Packed.F z,Packed.G z,?_⟩
    unfold node
    rw [decodePair]
    exact h

theorem cmpCourse (a b : M) :
    at2 comparePR a b=courseM compareBody (pairN a b) := by
  unfold at2 comparePR
  simp only [twoE,oneE,pairE,Equations.proj,push0,push1]
  rw [courseEqM]
  rfl

theorem cmpZeroZero : at2 comparePR (Z:M) Z=Z := by
  unfold comparePR at2
  simp only [twoE,oneE,pairE,Equations.proj,push0,push1]
  unfold at2 compareBody
  simp only [chooseE,oneE,fE,gE,Equations.proj,push0,fstPair,sndPair,condZ,Equations.zero]

theorem cmpZeroNode (i a t : M) : at2 comparePR Z (node i a t)=Aperture.PRA.O := by
  unfold comparePR at2
  simp only [twoE,oneE,pairE,Equations.proj,push0,push1]
  unfold at2 compareBody
  simp only [chooseE,oneE,fE,gE,Equations.proj,push0,fstPair,sndPair,condZ,node,condS,incE,Equations.zero]
  rfl

theorem cmpNodeZero (i a t : M) : at2 comparePR (node i a t) Z=Z := by
  unfold comparePR at2
  simp only [twoE,oneE,pairE,Equations.proj,push0,push1]
  unfold at2 compareBody
  simp only [chooseE,oneE,fE,gE,Equations.proj,push0,fstPair,sndPair,condZ,node,condS,Equations.zero]

private def argCode : PR 2 :=
  pair (one first (one second (one pred (one first (.proj 0)))))
    (one first (one second (one pred (one second (.proj 0)))))

private def tailCode : PR 2 :=
  pair (one second (one second (one pred (one first (.proj 0)))))
    (one second (one second (one pred (one second (.proj 0)))))

private theorem argCodeEval (i j a b t u w : M) :
    at2 argCode (pairN (node i a t) (node j b u)) w=pairN a b := by
  unfold argCode at2
  simp only [pairE,oneE,fE,gE,predE,Equations.proj,push0,fstPair,sndPair,node,predS]

private theorem tailCodeEval (i j a b t u w : M) :
    at2 tailCode (pairN (node i a t) (node j b u)) w=pairN t u := by
  unfold tailCode at2
  simp only [pairE,oneE,fE,gE,predE,Equations.proj,push0,fstPair,sndPair,node,predS]

private theorem bodySameTail (i a t u w : M) :
    at2 compareBody (pairN (node i a t) (node i a u)) w=
      at2 (prev tailCode) (pairN (node i a t) (node i a u)) w := by
  unfold at2 compareBody
  simp only [chooseE,oneE,fE,gE,Equations.proj,push0,fstPair,sndPair,node,condS]
  rw [ltIfNo]
  · rw [eqIfSame,eqIfSame]
    · rfl
    · simp only [oneE,fE,gE,predE,Equations.proj,push0,fstPair,sndPair,predS]
    · simp only [oneE,fE,gE,predE,Equations.proj,push0,fstPair,sndPair,predS]
  · simp only [oneE,fE,gE,predE,Equations.proj,push0,fstPair,sndPair,predS]
    exact leR _

private theorem bodySameArg (i a b t u w : M) (h : a≠b) :
    at2 compareBody (pairN (node i a t) (node i b u)) w=
      at2 (prev argCode) (pairN (node i a t) (node i b u)) w := by
  unfold at2 compareBody
  simp only [chooseE,oneE,fE,gE,Equations.proj,push0,fstPair,sndPair,node,condS]
  rw [ltIfNo]
  · rw [eqIfSame,eqIfDiff]
    · rfl
    · simpa only [oneE,fE,gE,predE,Equations.proj,push0,fstPair,sndPair,predS] using h
    · simp only [oneE,fE,gE,predE,Equations.proj,push0,fstPair,sndPair,predS]
  · simp only [oneE,fE,gE,predE,Equations.proj,push0,fstPair,sndPair,predS]
    exact leR _

theorem cmpSameTail (i a t u : M) :
    at2 comparePR (node i a t) (node i a u)=at2 comparePR t u := by
  rw [cmpCourse,cmpCourse,courseEqM _ (pairN (node i a t) (node i a u))]
  rw [bodySameTail,prevCorrectM]
  · rw [tailCodeEval]
  · rw [tailCodeEval]
    exact pairStrict (nodeTailLT _ _ _) (nodeTailLT _ _ _)

theorem cmpSameArg (i a b t u : M) (h : a≠b) :
    at2 comparePR (node i a t) (node i b u)=at2 comparePR a b := by
  rw [cmpCourse,cmpCourse,courseEqM _ (pairN (node i a t) (node i b u))]
  rw [bodySameArg _ _ _ _ _ _ h,prevCorrectM]
  · rw [argCodeEval]
  · rw [argCodeEval]
    exact pairStrict (nodeArgLT _ _ _) (nodeArgLT _ _ _)

#print axioms cmpSameTail
#print axioms cmpSameArg
end ParameterFreeReaders.Buchholz.PRAModel
