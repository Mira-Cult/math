import OrdinalAnalysisAdaptersPAClockReflection436.ProperDispatchCases
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalLaws
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]

theorem localResource (L:CoreLeafOps) (leaf cap grow:PR 1)(N q j:M)
    (hq:properCore leaf q)(ht:tM q=lit 1):
    localPoint leaf cap grow q j (fixedCell L N q j) (fixedCell L N q Z) := by
  have he : q=resourceNode (dM q) (ordM q) (uM q) := by
    cases properCoreRead leaf q hq with
    | resource _ _ eq => exact eq
    | acc t => exact False.elim (numeralNe 1 2 (by decide) (ht.symm.trans t))
    | cut t => exact False.elim (numeralNe 1 3 (by decide) (ht.symm.trans t))
    | invert t => exact False.elim (numeralNe 1 4 (by decide) (ht.symm.trans t))
    | reduce t => exact False.elim (numeralNe 1 5 (by decide) (ht.symm.trans t))
    | elim t => exact False.elim (numeralNe 1 6 (by decide) (ht.symm.trans t))
    | source t => exact False.elim (numeralNe 1 7 (by decide) (ht.symm.trans t))
  have eend : endM q=resourceEnd (dM q) (uM q) :=
    (congrArg endM he).trans (resourceNodeFields _ _ _).1
  rw [fixedCellResource L N q j ht,fixedCellResource L N q Z ht]
  let r := ruleViewM Z (absLit (dM q)) (dM q)
    (cond (uM q) (memLit (dM q)) (memLit (S (dM q))))
  have fields := ruleViewFields Z (absLit (dM q)) (dM q)
    (cond (uM q) (memLit (dM q)) (memLit (S (dM q))))
  change localPoint leaf cap grow q j (resultM r q Z) (resultM r q Z)
  have tr:rtag r=Z:=fields.1
  refine localMk leaf cap grow q j r q Z r q Z ((tagTerminalShape _ _ _ tr).mpr ?_)
    (stableRefl r) ?_ (fun h=>False.elim (h tr))
  · right
    have br : rbranch r=cond (uM q) (memLit (dM q)) (memLit (S (dM q))) := fields.2.2.2
    rw [br,eend,resourceEnd]
    by_cases z:uM q=Z
    · rw [z,condZ,ite_eq_left rfl]
      exact ⟨memberHead _ _,(literalTruthRead _).mpr (.inl (fstPair _ _))⟩
    · rw [condNZ z,ite_eq_right z]
      exact ⟨memberTail _ _ _ (memberHead _ _),(literalTruthRead _).mpr (.inl (fstPair _ _))⟩
  · exact ⟨fun h=>False.elim (numeralNe 0 4 (by decide) (tr.symm.trans h)),
      fun h=>False.elim (numeralNe 0 6 (by decide) (tr.symm.trans h))⟩
#print axioms localResource
end PALogic.Spec.PA.Signed.Preproof
