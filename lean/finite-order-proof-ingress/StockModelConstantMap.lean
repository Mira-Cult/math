import StockModelPackedMap
import StockModelIndexedAudit
import StockOriginalLaunchIngress

/-! A length-preserving zero map on the actual historical mapVec. The
model induction is indexed by the packed word via its actual table. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelConstantMap
open Bridge Code
open StockIndexedUnifiedPRRawPaintRows (mapVec mapStep)
open StockIndexedUnifiedPRRawRoles (lenPR repeatPR)
open StockModelInferTableAt (result)
open StockModelIndexedAudit (localScore every_row)
open StockOriginalLaunchIngress (emptyCtx empty_zero empty_succ)
open StockActualTable (length_zero length_cons)
open StockPairRaw (cons_eta)
variable {M : Type} [Ops M] [Model M]

def checkPR : PR 3 :=
  let i := PR.proj 0
  let row := PR.proj 1
  eqIf row (two repeatPR (one lenPR i) .zero) .zero (inc .zero)

theorem checked (f : PR 2) (cfg i : M) :
    localScore (mapStep f) checkPR cfg i = Z ↔
      at2 (mapVec f) i cfg = emptyCtx (at1 lenPR i) := by
  let v := push i (push (result (mapStep f) cfg i) (push cfg Fin.elim0))
  have v0 : v 0 = i := rfl
  have v1 : v 1 = at2 (mapVec f) i cfg := rfl
  have old : eval (.proj 1) v = at2 (mapVec f) i cfg := by rw [Equations.proj,v1]
  have new : eval (two repeatPR (one lenPR (.proj 0)) .zero) v = emptyCtx (at1 lenPR i) := by
    rw [twoE,oneE,Equations.proj,v0,Equations.zero]
    rfl
  change eval checkPR v = Z ↔ _
  unfold checkPR
  by_cases e : at2 (mapVec f) i cfg = emptyCtx (at1 lenPR i)
  · rw [eqIfSame _ _ _ _ _ (old.trans (e.trans new.symm)),Equations.zero]
    exact ⟨fun _ => e,fun _ => rfl⟩
  · rw [eqIfDiff _ _ _ _ _ (fun z => e (old.symm.trans (z.trans new))),incE,Equations.zero]
    exact ⟨fun z => False.elim (Equations.nz _ z),fun z => False.elim (e z)⟩

theorem exact (f : PR 2) (cfg w : M) (all : ∀ a : M, at2 f a cfg = Z) :
    at2 (mapVec f) w cfg = emptyCtx (at1 lenPR w) := by
  apply (checked f cfg w).mp
  apply every_row
  intro i earlier
  apply (checked f cfg i).mpr
  by_cases e : i = Z
  · rw [e,StockModelPackedMap.nil,length_zero,empty_zero]
  · have q := (checked f cfg (tail i)).mp (earlier (tail i) (by
      have h := consGrows (head i) (tail i)
      rwa [cons_eta i e] at h))
    have r : at2 (mapVec f) (consN (head i) (tail i)) cfg =
        emptyCtx (at1 lenPR (consN (head i) (tail i))) := by
      rw [StockModelPackedMap.cons,all,length_cons,empty_succ,q]
    rwa [cons_eta i e] at r

#print axioms exact
end Aperture.PRA.StockModelConstantMap
