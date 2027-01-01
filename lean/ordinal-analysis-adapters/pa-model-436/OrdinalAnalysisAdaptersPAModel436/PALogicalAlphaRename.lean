import OrdinalAnalysisAdaptersPAModel436.PALogicalAlphaFreeLow
import OrdinalAnalysisAdaptersPAModel436.PAModelRenameChain

/-! An actual capture-safe low-namespace alpha-renaming leaves the
computed logical alpha normal form literally unchanged. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]

theorem logicalAlphaAllRename (o x z a : M) (hx : x<ₚo) (hz : z<ₚo) (ha : a<ₚo)
    (hv : at1 formHeightPR a≠Z) (hf : at2 freePR a z=Z)
    (hs : at2 safePR a (pairN x (pairN Z z))≠Z) (hxz : x≠z) :
    at2 logicalAlphaRawPR (pairN (lit 5) (pairN x a)) o =
    at2 logicalAlphaRawPR (pairN (lit 5) (pairN z (at2 formSubPR a (pairN x (pairN Z z))))) o := by
  rw [logicalAlphaAll,logicalAlphaAll,logicalSizeAll,logicalSizeAll,
    logicalSizeSub x (pairN Z z) a hv,
    logicalAlphaSubstitute o x (pairN Z z) hx (by rw [termVar]; exact Equations.nz _) a ha hv hs]
  let y := o⊕ₚ S (at1 logicalSizePR a)
  change pairN (lit 5) (pairN y (at2 formSubPR (at2 logicalAlphaRawPR a o) (pairN x (pairN Z y)))) =
    pairN (lit 5) (pairN y (at2 formSubPR (at2 formSubPR (at2 logicalAlphaRawPR a o) (pairN x (pairN Z z))) (pairN z (pairN Z y))))
  rw [formRenameChain x z y hxz _ (logicalAlphaValidRaw o a hv)
    (logicalAlphaFreeLow o z (leTrans (leStep _) hz) a hv hf)
    (by rw [logicalAlphaSafeOutside o x z a hv (Or.inl (leTrans (leStep _) hz))];exact Equations.nz _)]

#print axioms logicalAlphaAllRename
end PALogic.Spec.PA.NumericSyntax.Model
