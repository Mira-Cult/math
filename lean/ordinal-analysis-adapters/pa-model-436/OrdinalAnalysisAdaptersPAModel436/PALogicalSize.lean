import OrdinalAnalysisAdaptersPAModel436.PAAlphaTransport

/-! Formula skeleton size ignores all term syntax. Hence variable
renaming and arbitrary term substitution never change the binder
namespace chosen by the logical alpha normalizer. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local simp] oneE twoE fE gE fstPair sndPair constE Equations.proj Equations.zero chooseE incE condZ pairE rowParam rowI rowPK rowPA rowPL rowPR

def logicalSizeStep : PR 3 :=
  eqIf pK (constant 3) (inc (add (pLook pL) (pLook pR)))
    (eqIf pK (constant 4) (inc (pLook pA))
      (eqIf pK (constant 5) (inc (pLook pR)) (constant 1)))
def logicalSizePR : PR 1 := two (paramCoursePR logicalSizeStep) (.proj 0) .zero

theorem logicalSizeEval (n : M) : at1 logicalSizePR n=eval logicalSizeStep (pRow logicalSizeStep n Z) := by
  rw [logicalSizePR]
  unfold at1
  rw [twoE,Equations.proj,Equations.zero]
  change at2 (paramCoursePR logicalSizeStep) n Z=_
  rw [paramCourseExact];rfl

theorem logicalSizeAtom (k : Nat) (a b : M) (h:k=0 ∨ k=1) :
    at1 logicalSizePR (pairN (lit k) (pairN a b))=O := by
  rcases h with rfl|rfl <;> rw [logicalSizeEval] <;> unfold logicalSizeStep <;>
    simp only [eqIfE',rowPK,constE,litEqM,show ¬(0:Nat)=3 by decide,show ¬(0:Nat)=4 by decide,
      show ¬(0:Nat)=5 by decide,show ¬(1:Nat)=3 by decide,show ¬(1:Nat)=4 by decide,
      show ¬(1:Nat)=5 by decide,ite_false] <;> rfl

theorem logicalSizeImp (a b : M) :
    at1 logicalSizePR (pairN (lit 3) (pairN a b))=S (at1 logicalSizePR a⊕ₚat1 logicalSizePR b) := by
  rw [logicalSizeEval];unfold logicalSizeStep
  simp only [eqIfE',rowPK,constE,litEqM,ite_true,incE,addE]
  rw [paramLookL _ _ _ _ _ (litNZ 3 (by decide)),paramLookR _ _ _ _ _ (litNZ 3 (by decide))]
  simp only [logicalSizePR,at1,twoE,Equations.proj,Equations.zero];rfl
theorem logicalSizeNeg (a : M) :
    at1 logicalSizePR (pairN (lit 4) a)=S (at1 logicalSizePR a) := by
  rw [logicalSizeEval];unfold logicalSizeStep
  simp only [eqIfE',rowPK,constE,litEqM,show ¬(4:Nat)=3 by decide,ite_false,ite_true,incE]
  rw [paramLookA _ _ _ _ (litNZ 4 (by decide))]
  simp only [logicalSizePR,at1,twoE,Equations.proj,Equations.zero];rfl
theorem logicalSizeAll (x a : M) :
    at1 logicalSizePR (pairN (lit 5) (pairN x a))=S (at1 logicalSizePR a) := by
  rw [logicalSizeEval];unfold logicalSizeStep
  simp only [eqIfE',rowPK,constE,litEqM,show ¬(5:Nat)=3 by decide,show ¬(5:Nat)=4 by decide,ite_false,ite_true,incE]
  rw [paramLookR _ _ _ _ _ (litNZ 5 (by decide))]
  simp only [logicalSizePR,at1,twoE,Equations.proj,Equations.zero];rfl

theorem logicalSizePositive : ∀ n : M, at1 formHeightPR n≠Z → at1 logicalSizePR n≠Z := by
  intro n hv
  let k := F n
  let a := G n
  let b := F a
  let c := G a
  have hp : pairN k a=n := decodePair _
  have hd : pairN b c=a := decodePair _
  by_cases h0 : k=Z
  · rw [←hp,h0,←hd]
    change at1 logicalSizePR (pairN (lit 0) (pairN b c))≠Z
    rw [logicalSizeAtom 0 _ _ (Or.inl rfl)]
    exact Equations.nz _
  by_cases h1 : k=lit 1
  · rw [←hp,h1,←hd,logicalSizeAtom 1 _ _ (Or.inr rfl)];exact Equations.nz _
  by_cases h3 : k=lit 3
  · rw [←hp,h3,←hd,logicalSizeImp];exact Equations.nz _
  by_cases h4 : k=lit 4
  · rw [←hp,h4,logicalSizeNeg];exact Equations.nz _
  by_cases h5 : k=lit 5
  · rw [←hp,h5,←hd,logicalSizeAll];exact Equations.nz _
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

theorem logicalSizeSub (x t : M) : ∀ n : M, at1 formHeightPR n≠Z →
    at1 logicalSizePR (at2 formSubPR n (pairN x t))=at1 logicalSizePR n := by
  refine strongQF (fun n : M=>at1 formHeightPR n≠Z →
    at1 logicalSizePR (at2 formSubPR n (pairN x t))=at1 logicalSizePR n) (by pra_matrix) ?_
  intro n ih hv
  let k := F n
  let a := G n
  let b := F a
  let c := G a
  have hp : pairN k a=n := decodePair _
  have hd : pairN b c=a := decodePair _
  by_cases h0 : k=Z
  · rw [←hp,h0,←hd]
    change at1 logicalSizePR (at2 formSubPR (pairN (lit 0) (pairN b c)) (pairN x t))=at1 logicalSizePR (pairN (lit 0) (pairN b c))
    rw [subAtom 0 _ _ _ (Or.inl rfl),logicalSizeAtom 0 _ _ (Or.inl rfl),logicalSizeAtom 0 _ _ (Or.inl rfl)]
  by_cases h1 : k=lit 1
  · rw [←hp,h1,←hd,subAtom 1 _ _ _ (Or.inr rfl),logicalSizeAtom 1 _ _ (Or.inr rfl),logicalSizeAtom 1 _ _ (Or.inr rfl)]
  by_cases h3 : k=lit 3
  · have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,formImp] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h3,←hd,subImp,logicalSizeImp,logicalSizeImp,ih b hb hvb,ih c hc hvc]
  by_cases h4 : k=lit 4
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h4,formNeg] at hv
    rw [←hp,h4,subNeg,logicalSizeNeg,logicalSizeNeg,ih a ha ((uPos _).mp hv)]
  by_cases h5 : k=lit 5
  · have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h5,←hd,formAll] at hv
    rw [←hp,h5,←hd,subAll]
    split
    · rfl
    · rw [logicalSizeAll,logicalSizeAll,ih c hc ((uPos _).mp hv)]
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

#print axioms logicalSizeSub
end PALogic.Spec.PA.NumericSyntax.Model
