import OrdinalAnalysisAdaptersPAClockReflection436.SelectedSourceState
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]

def markerStateGuardPR (leaf leafCap keyOf:PR 1):PR 2:=
  let q:=PR.proj (0:Fin 2)
  let s:=PR.proj (1:Fin 2)
  let p:=one stateProof s
  let w:=one stateRoster s
  let k:=one stateCap s
  let key:=one stateKey s
  let seq:=one endP p
  bitAnd (eqGuard key (one keyOf q))
    (bitAnd (one (properCorePR leaf) p)
      (bitAnd (eqGuard (one cutP p) .zero)
        (bitAnd (leGuard (constant 4) k)
          (bitAnd (leGuard (one first key) k)
            (bitAnd (leGuard (one second key) k)
              (bitAnd (leGuard (one (coreCapPR leafCap) p) k)
                (two coveragePR seq (queryKeyPR key w k seq))))))))

def MarkerStateOK (leaf leafCap keyOf:PR 1)(q s:M):Prop:=
  stateKeyM s=at1 keyOf q∧
  properCore leaf (stateProofM s)∧cutM (stateProofM s)=Z∧
  lit 4≤ₚstateCapM s∧F (stateKeyM s)≤ₚstateCapM s∧G (stateKeyM s)≤ₚstateCapM s∧
  coreCap leafCap (stateProofM s)≤ₚstateCapM s∧
  at2 coveragePR (endM (stateProofM s)) (candidateKey (stateKeyM s) (stateRosterM s) (stateCapM s) (endM (stateProofM s)))=O

theorem markerStateGuardExact (leaf leafCap keyOf:PR 1)(q s:M):
    at2 (markerStateGuardPR leaf leafCap keyOf) q s=O↔MarkerStateOK leaf leafCap keyOf q s:=by
  unfold markerStateGuardPR eqGuard at2
  simp only [bitAndEval,eqGuardEval,leGuardExact,oneE,twoE,Equations.proj,Equations.zero,constE,queryKeyPR,pairE]
  change at1 stateKey s=at1 keyOf q∧properCore leaf (at1 stateProof s)∧cutM (at1 stateProof s)=Z∧
    lit 4≤ₚat1 stateCap s∧F (at1 stateKey s)≤ₚat1 stateCap s∧G (at1 stateKey s)≤ₚat1 stateCap s∧
    coreCap leafCap (at1 stateProof s)≤ₚat1 stateCap s∧
    at2 coveragePR (endM (at1 stateProof s)) (candidateKey (at1 stateKey s) (at1 stateRoster s) (at1 stateCap s) (endM (at1 stateProof s)))=O↔_
  rw [stateKeyExact,stateProofExact,stateCapExact,stateRosterExact]
  rfl
theorem markerStateOutput (leaf leafCap keyOf:PR 1)(q s:M)(hg:MarkerStateOK leaf leafCap keyOf q s)
    (stop:at1 stateStopPR s=O):
    let key:=at1 keyOf q
    let z:=at1 stateOutputPR s
    at3 PALogic.Spec.PA.NumericSyntax.SigmaReceipt.verifyPR (F key) (PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model.packTwoM (G key) (F z)) (G z)=O:=by
  dsimp only
  rw [stateStopExact] at stop
  rw [stateOutputExact,←hg.1]
  have eq:stateKeyM s=pairN (F (stateKeyM s)) (G (stateKeyM s)):=(decodePair _).symm
  rw [eq] at stop ⊢
  rw [fstPair,sndPair]
  exact successRosterOutput _ _ _ _ stop
#print axioms markerStateGuardExact
#print axioms markerStateOutput
end PALogic.Spec.PA.Signed.FalsePlan
