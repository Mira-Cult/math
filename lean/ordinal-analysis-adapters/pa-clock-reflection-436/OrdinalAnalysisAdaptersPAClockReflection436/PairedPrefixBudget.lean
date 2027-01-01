import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixTarget
import OrdinalAnalysisAdaptersPAClockReflection436.SourceCrossBudget
import OrdinalAnalysisAdaptersPAClockReflection436.EnvironmentLookupBound
import OrdinalAnalysisAdaptersPAClockReflection436.GroundedTermLogBound
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
namespace PALogic.Spec.PA.Signed.PairedPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.PairedIdentity
open PALogic.Spec.PA.Signed.NormalizedIdentity (normalM)
open PALogic.Spec.PA.Signed.Preproof
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] logicalSizePR termHeightPR formHeightPR

theorem groundBodySize (f:M)(slot:Nat)(h:VForm (sourceField slot (MP.proofM f))):
    at1 logicalSizePR (sourceGroundBody slot (MP.proofM f) (MP.envM f))=
      at1 logicalSizePR (G (sourceField slot (MP.proofM f))) := by
  rw [sourceGroundBodyRead]
  exact groundExceptSize _ _ _ ((vFormIff _).mp h).2 _

theorem groundBodyHeight (f:M)(slot:Nat)(h:VForm (sourceField slot (MP.proofM f))):
    at1 formHeightPR (sourceGroundBody slot (MP.proofM f) (MP.envM f))≠Z:=by
  rw [sourceGroundBodyRead]
  exact groundExceptValid _ _ _ ((vFormIff _).mp h).2 _

theorem pairCountBudget (u d:M)(h:u≤ₚS d):S (u⊕ₚu)≤ₚsyntaxBudget d:=by
  have vv: u⊕ₚu≤ₚS d⊕ₚS d:=leTrans (leAddRight h _) (leAddLeft _ h)
  unfold syntaxBudget
  have t : S d⊕ₚS d ≤ₚ (S d⊕ₚS d)⊕ₚ(S d⊕ₚS d):=by
    have z:=leAddLeft (S d⊕ₚS d) (leZ (S d⊕ₚS d));rwa [addZ] at z
  exact leTrans (leSucc (leTrans vv t)) (leStep _)

theorem pair7TailBudget (f d:M)(h:sourceValid f)(t:tag f=lit 7)(bound:G (MP.proofM f)≤ₚd):
    PairedProper.tail (normalM (pair7M f))≤ₚcrossBudget d:=by
  have hbody:VForm (sourceField 2 (MP.proofM f)):=(acceptedAllElimGroundedMachine (MP.proofM f) (MP.formM f) (MP.envM f) h t).2.1
  have sz:at1 logicalSizePR (substN (body7 f) (x f) (term1 f))≤ₚS d:=by
    change at1 logicalSizePR (at2 formSubPR (sourceGroundBody 2 (MP.proofM f) (MP.envM f)) (pairN (x f) (term1 f)))≤ₚS d
    rw [logicalSizeSub _ _ _ (groundBodyHeight f 2 hbody)]
    rw [groundBodySize f 2 hbody]
    exact leTrans (sourceFieldLogicalBound _ _ hbody) (leSucc bound)
  rw [PairedProper.tailNormal,pairedCount,pair7RawFields,pairCountExact,(pairNodeFields ..).1,ite_eq_left rfl,(pairNodeFields ..).2.1]
  exact leTrans (tripleMono (pairCountBudget _ _ sz)) (leStep _)

theorem eq9TailBudget (f d:M)(h:sourceValid f)(t:tag f=lit 9)(bound:G (MP.proofM f)≤ₚd)(k:F (eq9M f)≠Z):
    PairedProper.tail (normalM (G (eq9M f)))≤ₚcrossBudget d:=by
  have hbody:VForm (sourceField 3 (MP.proofM f)):=(acceptedEqSubstGroundedMachine (MP.proofM f) (MP.formM f) (MP.envM f) h t).2.2.1
  have sz:at1 logicalSizePR (substN (body9 f) (x f) (term2 f))≤ₚS d:=by
    change at1 logicalSizePR (at2 formSubPR (sourceGroundBody 3 (MP.proofM f) (MP.envM f)) (pairN (x f) (term2 f)))≤ₚS d
    rw [logicalSizeSub _ _ _ (groundBodyHeight f 3 hbody)]
    rw [groundBodySize f 3 hbody]
    exact leTrans (sourceFieldLogicalBound _ _ hbody) (leSucc bound)
  have same:at2 termEvalPR (term1 f) (MP.envM f)=at2 termEvalPR (term2 f) (MP.envM f):=by
    by_contra ne;rw [eq9Raw,ite_eq_right ne,fstPair] at k;exact k rfl
  rw [PairedProper.tailNormal,pairedCount,eq9Raw,ite_eq_left same,sndPair,sndPair,pairCountExact,(pairNodeFields ..).1,ite_eq_left rfl,(pairNodeFields ..).2.1]
  exact leTrans (tripleMono (pairCountBudget _ _ sz)) (leStep _)

/-- Literal original equality/elimination witness in every PRA model:
use the original syntax code and saved environment, not the expanded
numeral syntax. -/
theorem witnessLogBudget (f C:M)(h:sourceValid f)(t:tag f=lit 7)(bound:G (MP.proofM f)≤ₚC)
    (env:SourceLeaf.envMax (MP.envM f)≤ₚC):witness f≤ₚpower3 (timesM (S C) (S C)):=by
  have ht:VTerm (sourceField 1 (MP.proofM f)):=(acceptedAllElimGroundedMachine (MP.proofM f) (MP.formM f) (MP.envM f) h t).1
  rw [witnessExact,term1,sourceGroundTermRead]
  apply groundedCanonicalTermCodeLogBound _ _ _ _ _ ht (leTrans (sourceFieldRawBound _ _) bound)
  intro i
  exact leTrans (SourceLeaf.envMaxLookup i _) (leTrans env (leTrans (leStep _) (power3Growth C)))

#print axioms pair7TailBudget
#print axioms eq9TailBudget
#print axioms witnessLogBudget
end PALogic.Spec.PA.Signed.PairedPrefix
