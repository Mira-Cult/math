import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
namespace PALogic.Spec.PA.Signed.PairedPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.PairedIdentity
open PALogic.Spec.PA.Signed.NormalizedIdentity (normalM)
open PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix (rawL rawR leftImp rightImp)
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.Signed.Identity (instNumeralRawRead)
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] logicalSizePR formHeightPR termHeightPR principalPR formSubPR

def x (f:M):M:=sourceField 0 (MP.proofM f)
def term1 (f:M):M:=sourceGroundTerm 1 (MP.proofM f) (MP.envM f)
def term2 (f:M):M:=sourceGroundTerm 2 (MP.proofM f) (MP.envM f)
def body7 (f:M):M:=sourceGroundBody 2 (MP.proofM f) (MP.envM f)
def body9 (f:M):M:=sourceGroundBody 3 (MP.proofM f) (MP.envM f)
def sourceValid (f:M):Prop:=VProof (MP.proofM f) (MP.formM f)
theorem witnessExact (f:M):witness f=at2 termEvalPR (term1 f) (MP.envM f):=by
  unfold witness witness7PR term1 at1
  rw [twoE,groundedSubTermDirect]
  rfl

theorem root7 (f:M)(h:sourceValid f)(t:tag f=lit 7):
    root f=impN (allN (x f) (body7 f)) (substN (body7 f) (x f) (term1 f)):=
  (acceptedAllElimGroundedMachine _ _ _ h t).2.2.2.2.2
theorem root9 (f:M)(h:sourceValid f)(t:tag f=lit 9):
    root f=impN (eqN (term1 f) (term2 f)) (impN (substN (body9 f) (x f) (term1 f)) (substN (body9 f) (x f) (term2 f))):=
  (acceptedEqSubstGroundedMachine _ _ _ h t).2.2.2.2.2.2.2.2.2

theorem pair7State (f:M)(h:sourceValid f)(t:tag f=lit 7):pairedValid (pair7M f):=
  acceptedGroundedAllElimState MP.proofP MP.formP MP.envP MP.sideP (push f Fin.elim0) h t

theorem eq9State (f:M)(h:sourceValid f)(t:tag f=lit 9):
    (F (eq9M f)=O∧pairedValid (G (eq9M f)))∨
    (F (eq9M f)=Z∧member (F (G (eq9M f))) (G (G (eq9M f)))∧F (F (G (eq9M f)))=O∧
      ¬Identity.atomTruth (G (F (G (eq9M f)))) (MP.envM f)):=
  acceptedGroundedEqSubstState MP.proofP MP.formP MP.envP MP.sideP (push f Fin.elim0) h t

/-- Field readback from actual constructed pair, with the precise
expanded original side sequent and the original finite term witness. -/
theorem pair7RawFields (f:M):
    G (pair7M f)=pairNodeM Z (substN (body7 f) (x f) (term1 f))
      (instRaw (x f) (body7 f) (witness f))
      (Identity.quantExtend (rawNeg (allN (x f) (body7 f)))
        (Identity.disjExtend (impN (allN (x f) (body7 f)) (substN (body7 f) (x f) (term1 f))) (base f)) (witness f)) Z:=by
  unfold pair7M pair7PR groundedAllElimState at1
  rw [pairE,sndPair]
  unfold allElimPrefixCore
  simp only [pairNodeExact,Equations.zero,subst,twoE,Aperture.PRA.Packed.Parametric.threeEActual,pairE,imp,all,
    binModel,constE,negativePR,instNumeralRawRead,groundedSourceEndRead,groundedSubBodyDirect,groundedSubTermDirect,sourceArgDirect]
  unfold base
  rw [GroundedMP.frameEndExact,witnessExact]
  rfl

theorem pair7Target (f:M)(h:sourceValid f)(t:tag f=lit 7):
    PairedProper.Valid (normalM (pair7M f)) ∧
    PairedProper.endM (normalM (pair7M f))=
      consN (viewLeft (rawNeg (rawL (root f))) (witness f)) (w2 f):=by
  have raw:=pair7RawFields f
  have r:=root7 f h t
  refine ⟨PairedProper.normalValid _ ⟨pair7State f h t,?_⟩,?_⟩
  · unfold PairedProper.MarkerOK
    rw [raw,(pairNodeFields ..).1]
    exact fun z=>False.elim (Equations.nz _ z.symm)
  · rw [PairedProper.endNormal,raw,(pairNodeFields ..).2.2.2.1,w2,r,leftImp,Identity.quantExtendNeg]
    rw [viewLeft,principalAllNeg,pv,sndPair,fstPair]

theorem eq9Raw (f:M):
    eq9M f=if at2 termEvalPR (term1 f) (MP.envM f)=at2 termEvalPR (term2 f) (MP.envM f) then
      pairN O (pairN (MateData.mk (body9 f) (x f) (term2 f) (term1 f)).encode
        (pairNodeM Z (substN (body9 f) (x f) (term2 f)) (substN (body9 f) (x f) (term1 f))
          (Identity.disjExtend (impN (substN (body9 f) (x f) (term1 f)) (substN (body9 f) (x f) (term2 f)))
            (Identity.disjExtend (impN (eqN (term1 f) (term2 f)) (impN (substN (body9 f) (x f) (term1 f)) (substN (body9 f) (x f) (term2 f)))) (base f))) Z))
    else pairN Z (pairN (rawNeg (eqN (term1 f) (term2 f)))
      (Identity.disjExtend (impN (substN (body9 f) (x f) (term1 f)) (substN (body9 f) (x f) (term2 f)))
        (Identity.disjExtend (impN (eqN (term1 f) (term2 f)) (impN (substN (body9 f) (x f) (term1 f)) (substN (body9 f) (x f) (term2 f)))) (base f)))):=by
  unfold eq9M eq9PR groundedEqSubstState at1
  simp only [eqIfE',pairE,constE,Equations.zero,twoE,eqSubstMateCore,mateNodeRead,eqSubstPairCore,
    eqSubstPrefixWord,pairNodeExact,subst,imp,eq,binModel,negativePR,groundedSourceEndRead,
    groundedSubBodyDirect,groundedSubTermDirect,sourceArgDirect]
  unfold base
  rw [GroundedMP.frameEndExact]
  rfl

theorem eq9Target (f:M)(h:sourceValid f)(t:tag f=lit 9)(k:F (eq9M f)=O):
    PairedProper.Valid (normalM (G (eq9M f)))∧PairedProper.endM (normalM (G (eq9M f)))=w4 f:=by
  have r:=root9 f h t
  have raw:=eq9Raw f
  have same:at2 termEvalPR (term1 f) (MP.envM f)=at2 termEvalPR (term2 f) (MP.envM f):=by
    by_contra ne;rw [raw,ite_eq_right ne,fstPair] at k;exact Equations.nz _ k.symm
  have hq:pairedValid (G (eq9M f)):=by
    rcases eq9State f h t with a|a
    · exact a.2
    · rw [a.1] at k;exact False.elim (Equations.nz _ k.symm)
  refine ⟨PairedProper.normalValid _ ⟨hq,?_⟩,?_⟩
  · unfold PairedProper.MarkerOK
    rw [raw,ite_eq_left same,sndPair,sndPair,(pairNodeFields ..).1]
    exact fun z=>False.elim (Equations.nz _ z.symm)
  · rw [PairedProper.endNormal,raw,ite_eq_left same,sndPair,sndPair,(pairNodeFields ..).2.2.2.1,w4,w2,r,rightImp]

theorem eq9False (f:M)(h:sourceValid f)(t:tag f=lit 9)(k:F (eq9M f)=Z):
    F (G (eq9M f))=rawNeg (rawL (root f)) ∧
      G (G (eq9M f))=w4 f ∧ ¬Identity.atomTruth (rawL (root f)) Z:=by
  have r:=root9 f h t
  have raw:=eq9Raw f
  have ne:at2 termEvalPR (term1 f) (MP.envM f)≠at2 termEvalPR (term2 f) (MP.envM f):=by
    intro eq;rw [raw,ite_eq_left eq,fstPair] at k;exact Equations.nz _ k
  have fcts:=acceptedEqSubstGroundedMachine (MP.proofM f) (MP.formM f) (MP.envM f) h t
  have t1:=fcts.2.2.2.1
  have t2:=fcts.2.2.2.2.1
  have c1:=fcts.2.2.2.2.2.1
  have c2:=fcts.2.2.2.2.2.2.1
  rw [raw,ite_eq_right ne,sndPair,fstPair,sndPair,w4,w2,r,leftImp,rightImp]
  refine ⟨rfl,rfl,?_⟩
  change ¬Identity.atomTruth (pairN Z (pairN (term1 f) (term2 f))) Z
  rw [Identity.atomEqExact]
  change ¬at2 termEvalPR (sourceGroundTerm 1 (MP.proofM f) (MP.envM f)) Z = at2 termEvalPR (sourceGroundTerm 2 (MP.proofM f) (MP.envM f)) Z
  rw [termEvalClosed _ Z (MP.envM f) t1 c1,termEvalClosed _ Z (MP.envM f) t2 c2]
  exact ne

#print axioms pair7Target
#print axioms eq9Target
#print axioms eq9False
end PALogic.Spec.PA.Signed.PairedPrefix
