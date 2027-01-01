import OrdinalAnalysisAdaptersPAClockReflection436.ProperCapConstructors
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model PALogic.Spec.PA.Signed
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
theorem resourceNodeCap (cap leaf:PR 1)(n o mode C:M)
    (v:validM o=O)(large:lessM (consN Z Z) o=O)(hm:mode=Z∨mode=O)
    (hn:n≤ₚC)(one:O≤ₚC):coreCap cap (resourceNode n o mode)≤ₚC:=by
  have hp:=properResourceIntro leaf n o mode v large hm
  have fs:=nodeFields (O:M) (resourceEnd n mode) o Z Z n mode Z Z
  rw [←resourceNodeExact] at fs
  rw [capResource cap leaf _ hp fs.1]
  unfold dM
  rw [fs.2.1,fs.2.2.2.2.2.1]
  refine (normMaxLe _ _ _).mpr ⟨?_,hn⟩
  rcases hm with z|z
  · rw [z,resourceEnd,ite_eq_left rfl,resourceCons,memLit,fstPair,ite_eq_right (litNe 2 3 (by decide)),
      resourceCons,absLit,fstPair,ite_eq_left rfl,sndPair,resourceZero]
    exact (normMaxLe _ _ _).mpr ⟨hn,one⟩
  · rw [z,resourceEnd,ite_eq_right (show (O:M)≠Z from Equations.nz _),resourceCons,absLit,fstPair,ite_eq_left rfl,sndPair,
      resourceCons,memLit,fstPair,ite_eq_right (litNe 2 3 (by decide)),resourceZero]
    exact (normMaxLe _ _ _).mpr ⟨hn,one⟩

/-- A complete finite resource ladder retains all embedded cut indices
within the actual requested resource bound, in arbitrary PRA models. -/
theorem resourceReachCap (cap leaf:PR 1)(n o C:M)
    (v:validM o=O)(large:lessM (consN Z Z) o=O)(one:O≤ₚC)(hn:n≤ₚC):
    coreCap cap (resourceReach n o)≤ₚC:=by
  refine Model.induction (fun n:M=>n≤ₚC→coreCap cap (resourceReach n o)≤ₚC)
    (by unfold coreCap resourceReach LEq;pra_matrix) ?_ ?_ n hn
  · intro h;rw [resourceReachZero];exact resourceNodeCap cap leaf Z o Z C v large (.inl rfl) h one
  · intro a ih ha
    have hb:a≤ₚC:=leTrans (leStep _) ha
    have p:=resourceReachProper leaf a o v large
    have ff:=properCoreFields _ _ p.1
    have q:=resourceReachProper leaf (S a) o v large
    rw [resourceReachSucc] at q ⊢
    have ci:cutResourceIndex (absLit a)=a:=by unfold cutResourceIndex absLit;rw [fstPair,sndPair];simp
    exact capLogicalCut cap leaf _ _ _ C q.1 (by rw [ci];exact hb) (ih hb)
      (resourceNodeCap cap leaf _ _ _ _ ff.1 ff.2.1 (.inr rfl) hb one)

#print axioms resourceReachCap
end PALogic.Spec.PA.Signed.Preproof
