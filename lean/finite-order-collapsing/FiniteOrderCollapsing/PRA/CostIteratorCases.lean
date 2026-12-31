import FiniteOrderCollapsing.PRA.CostStepCases
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open PRALogic.ModelAutomation
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M]

theorem halfSplitM (n : M) :
    n=halfM n⊕ₚ halfM n ∨ n=S (halfM n⊕ₚ halfM n) := by
  apply Model.induction (fun n=> n=halfM n⊕ₚ halfM n ∨ n=S (halfM n⊕ₚ halfM n))
    (by unfold halfM;pra_matrix)
  · exact Or.inl (by rw [halfZeroM,addZ])
  · intro n h
    rcases h with h|h
    · have hn : n≠S (halfM n⊕ₚ halfM n) := by
        intro eq
        have e:=h.symm.trans eq
        apply notLT (halfM n⊕ₚ halfM n)
        change S (halfM n⊕ₚ halfM n)≤ₚ halfM n⊕ₚ halfM n
        rw [←e]
        exact leR _
      rw [halfSuccM,ite_eq_right hn]
      exact Or.inr (congrArg S h)
    · rw [halfSuccM,ite_eq_left h,addS,addSucc]
      exact Or.inl (congrArg S h)

theorem halfSuccPositiveM (i : M) (h : modTwoM i≠Z) :
    halfM (S i)≠Z := by
  rcases halfSplitM i with hi|hi
  · exact False.elim (h (by unfold modTwoM;rw [←hi,subSelf]))
  · rw [halfSuccM,ite_eq_left hi]
    exact Equations.nz _

theorem predLeM (x : M) : P x≤ₚ x := by
  by_cases h:x=Z
  · subst x; rw [predZ];exact leR _
  · have he: S (P x)=x:=pos h
    conv => rhs; rw [←he]
    exact leStep (P x)

theorem subLeM (x y : M) : x⊖ₚ y≤ₚ x := by
  apply Model.induction (fun y=>x⊖ₚ y≤ₚ x) (by pra_matrix)
  · rw [subZ];exact leR _
  · intro z ih
    rw [subS];exact leTrans (predLeM _) ih

theorem positiveSubLtM (x y : M) (hx : x≠Z) (hy : y≠Z) :
    x⊖ₚ y<ₚ x := by
  rw [←pos hy,subS]
  by_cases h : x⊖ₚ P y=Z
  · rw [h,predZ]
    rw [←pos hx]
    exact leSucc (leZ _)
  · change S (P (x⊖ₚ P y))≤ₚ x
    rw [pos h]
    exact subLeM _ _

theorem smallIndexM (i : M) (h : i<ₚ S (S Z)) (h' : i≠S Z) : i=Z := by
  have hl : i≤ₚ S Z := lePred h
  rcases ltOrEq hl with h|e
  · have hz : i≤ₚ Z := lePred h
    by_cases h0:i=Z
    · exact h0
    · have hh : S (P i)≤ₚ Z := by rw [pos h0];exact hz
      exact False.elim (noSuccZ _ hh)
  · exact False.elim (h' e)

theorem callIterChildCasesM {n f x i d : M}
    (h : callChildM (nodeM 2 [n,f]) x i=S d) :
    d=nodeM 0 [] ∨ ∃ j,j<ₚ n∧d=nodeM 3 [nodeM 0 [f],nodeM 4 [j,f,nodeM 0 [x]]] := by
  rw [callChildE] at h
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,eq_self,ite_true,ite_false,iteratorChildM] at h
  split at h
  · rename_i hi
    split at h
    · exact Or.inl (Equations.inj _ _ h).symm
    · rename_i hi'
      split at h
      · exact Or.inl (Equations.inj _ _ h).symm
      · rename_i hmod
        have hn : n≠Z := by
          intro hz
          subst n
          rw [addZ] at hi hi'
          have e:=smallIndexM i hi hi'
          subst i
          exact hmod (by unfold modTwoM;rw [halfZeroM,addZ,subZ])
        exact Or.inr ⟨_,positiveSubLtM _ _ hn (halfSuccPositiveM _ hmod), (Equations.inj _ _ h).symm⟩
  · exact False.elim (Equations.nz _ h.symm)

#print axioms callIterChildCasesM
end
end FiniteTrace.LazyNumeric
