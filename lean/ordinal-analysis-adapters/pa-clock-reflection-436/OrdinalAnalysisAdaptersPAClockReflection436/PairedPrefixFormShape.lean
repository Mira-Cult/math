import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixBudget
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace PALogic.Spec.PA.Signed.PairedPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Signed.NormalizedIdentity (viewM)
open PALogic.Spec.PA.Signed.MacroPrefix (rawL rawR leftImp rightImp)
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] formHeightPR termHeightPR formSubPR
private theorem ln (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

private theorem impValid (a b:M)(ha:at1 formHeightPR a≠Z)(hb:at1 formHeightPR b≠Z):at1 formHeightPR (impN a b)≠Z:=by rw [impN,formImp];exact (bPos _ _).mpr ⟨ha,hb⟩
private theorem allValid (x a:M)(ha:at1 formHeightPR a≠Z):at1 formHeightPR (allN x a)≠Z:=by rw [allN,formAll];exact (uPos _).mpr ha

theorem root7Shape (f:M)(h:sourceValid f)(ht:tag f=lit 7):
    at1 formHeightPR (root f)≠Z∧at1 formHeightPR (rawL (root f))≠Z∧at1 formHeightPR (rawR (root f))≠Z:=by
  have facts:=acceptedAllElimGroundedMachine (MP.proofM f) (MP.formM f) (MP.envM f) h ht
  have body:at1 formHeightPR (body7 f)≠Z:=groundBodyHeight f 2 facts.2.1
  have term:at1 termHeightPR (term1 f)≠Z:=facts.2.2.1
  have l:=allValid (x f) (body7 f) body
  have r:at1 formHeightPR (substN (body7 f) (x f) (term1 f))≠Z:=formSubHeight _ _ term _ body
  rw [root7 _ h ht,leftImp,rightImp]
  exact ⟨impValid _ _ l r,l,r⟩

theorem root9Shape (f:M)(h:sourceValid f)(ht:tag f=lit 9):
    at1 formHeightPR (root f)≠Z∧at1 formHeightPR (rawL (root f))≠Z∧at1 formHeightPR (rawR (root f))≠Z:=by
  have facts:=acceptedEqSubstGroundedMachine (MP.proofM f) (MP.formM f) (MP.envM f) h ht
  have body:at1 formHeightPR (body9 f)≠Z:=groundBodyHeight f 3 facts.2.2.1
  have t:at1 termHeightPR (term1 f)≠Z:=facts.2.2.2.1
  have u:at1 termHeightPR (term2 f)≠Z:=facts.2.2.2.2.1
  have e:at1 formHeightPR (eqN (term1 f) (term2 f))≠Z:=by unfold eqN;rw [formAtom _ _ 0 (.inl rfl)];exact (bPos _ _).mpr ⟨t,u⟩
  have l:at1 formHeightPR (substN (body9 f) (x f) (term1 f))≠Z:=formSubHeight _ _ t _ body
  have r:at1 formHeightPR (substN (body9 f) (x f) (term2 f))≠Z:=formSubHeight _ _ u _ body
  rw [root9 _ h ht,leftImp,rightImp]
  exact ⟨impValid _ _ e (impValid _ _ l r),e,impValid _ _ l r⟩


#print axioms root7Shape
#print axioms root9Shape
end PALogic.Spec.PA.Signed.PairedPrefix
