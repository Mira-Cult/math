import FiniteOrderCollapsing.PRA.CostStepCases
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M]

theorem sumZeroParts {x y : M} (h : x⊕ₚ y=Z) : x=Z ∧ y=Z := by
  rcases casesZS y with hy|⟨z,rfl⟩
  · subst y;rw [addZ] at h;exact ⟨h,rfl⟩
  · rw [addS] at h;exact False.elim (Equations.nz _ h)

theorem nextUniqueM {c i r s d e : M}
    (hr : nextM c i r=S d) (hs : nextM c i s=S e) :
    d=e ∧ fieldM 1 r=fieldM 1 s ∧ fieldM 2 r=fieldM 2 s := by
  rw [nextE] at hr hs
  simp only [selectM] at hr hs
  by_cases c0 : fieldM 0 c=lit 0
  · simp only [c0,ite_true] at hr
    exact False.elim (Equations.nz _ hr.symm)
  by_cases c1 : fieldM 0 c=lit 1
  · simp only [c0,c1,ite_false,ite_true,litEqIff,show (0:Nat)≠1 by decide,show (0:Nat)≠2 by decide,show (0:Nat)≠3 by decide,show (0:Nat)≠4 by decide,show (1:Nat)≠0 by decide,show (1:Nat)≠2 by decide,show (1:Nat)≠3 by decide,show (1:Nat)≠4 by decide,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (2:Nat)≠3 by decide,show (2:Nat)≠4 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,show (3:Nat)≠4 by decide,show (4:Nat)≠0 by decide,show (4:Nat)≠1 by decide,show (4:Nat)≠2 by decide,show (4:Nat)≠3 by decide] at hr hs
    split at hr
    · rename_i er
      split at hs
      · rename_i es
        exact ⟨Equations.inj _ _ (hr.symm.trans hs),(sumZeroParts er).1.trans (sumZeroParts es).1.symm,
          (sumZeroParts er).2.trans (sumZeroParts es).2.symm⟩
      · exact False.elim (Equations.nz _ hs.symm)
    · exact False.elim (Equations.nz _ hr.symm)
  by_cases c2 : fieldM 0 c=lit 2
  · simp only [c0,c1,c2,ite_false,ite_true,litEqIff,show (0:Nat)≠1 by decide,show (0:Nat)≠2 by decide,show (0:Nat)≠3 by decide,show (0:Nat)≠4 by decide,show (1:Nat)≠0 by decide,show (1:Nat)≠2 by decide,show (1:Nat)≠3 by decide,show (1:Nat)≠4 by decide,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (2:Nat)≠3 by decide,show (2:Nat)≠4 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,show (3:Nat)≠4 by decide,show (4:Nat)≠0 by decide,show (4:Nat)≠1 by decide,show (4:Nat)≠2 by decide,show (4:Nat)≠3 by decide] at hr hs
    split at hr
    · rename_i er
      split at hs
      · rename_i es
        exact ⟨Equations.inj _ _ (hr.symm.trans hs),(sumZeroParts er).1.trans (sumZeroParts es).1.symm,
          (sumZeroParts er).2.trans (sumZeroParts es).2.symm⟩
      · exact False.elim (Equations.nz _ hs.symm)
    · exact False.elim (Equations.nz _ hr.symm)
  by_cases c3 : fieldM 0 c=lit 3
  · simp only [c0,c1,c2,c3,ite_false,ite_true,litEqIff,show (0:Nat)≠1 by decide,show (0:Nat)≠2 by decide,show (0:Nat)≠3 by decide,show (0:Nat)≠4 by decide,show (1:Nat)≠0 by decide,show (1:Nat)≠2 by decide,show (1:Nat)≠3 by decide,show (1:Nat)≠4 by decide,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (2:Nat)≠3 by decide,show (2:Nat)≠4 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,show (3:Nat)≠4 by decide,show (4:Nat)≠0 by decide,show (4:Nat)≠1 by decide,show (4:Nat)≠2 by decide,show (4:Nat)≠3 by decide] at hr hs
    split at hr
    · exact False.elim (Equations.nz _ hr.symm)
    · rename_i hrvf
      split at hr
      · exact False.elim (Equations.nz _ hr.symm)
      · rename_i hrvx
        split at hs
        · exact False.elim (Equations.nz _ hs.symm)
        · rename_i hsvf
          split at hs
          · exact False.elim (Equations.nz _ hs.symm)
          · rename_i hsvx
            have eqf := verifyUniqueM (pos hrvf).symm (pos hsvf).symm
            have eqx := verifyUniqueM (pos hrvx).symm (pos hsvx).symm
            rw [eqf.2,eqx.2] at hr
            exact ⟨Equations.inj _ _ (hr.symm.trans hs),eqf.1,eqx.1⟩
  by_cases c4 : fieldM 0 c=lit 4
  · simp only [c0,c1,c2,c3,c4,ite_false,ite_true,litEqIff,show (0:Nat)≠1 by decide,show (0:Nat)≠2 by decide,show (0:Nat)≠3 by decide,show (0:Nat)≠4 by decide,show (1:Nat)≠0 by decide,show (1:Nat)≠2 by decide,show (1:Nat)≠3 by decide,show (1:Nat)≠4 by decide,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (2:Nat)≠3 by decide,show (2:Nat)≠4 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,show (3:Nat)≠4 by decide,show (4:Nat)≠0 by decide,show (4:Nat)≠1 by decide,show (4:Nat)≠2 by decide,show (4:Nat)≠3 by decide] at hr hs
    split at hr
    · rename_i er
      split at hs
      · rename_i es
        exact ⟨Equations.inj _ _ (hr.symm.trans hs),(sumZeroParts er).1.trans (sumZeroParts es).1.symm,
          (sumZeroParts er).2.trans (sumZeroParts es).2.symm⟩
      · exact False.elim (Equations.nz _ hs.symm)
    · exact False.elim (Equations.nz _ hr.symm)
  · simp only [c0,c1,c2,c3,c4,ite_false] at hr
    exact False.elim (Equations.nz _ hr.symm)

#print axioms nextUniqueM
end
end FiniteTrace.LazyNumeric
