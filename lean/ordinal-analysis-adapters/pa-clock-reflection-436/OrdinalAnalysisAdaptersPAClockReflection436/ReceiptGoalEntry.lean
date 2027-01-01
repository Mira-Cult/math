import OrdinalAnalysisAdaptersPAClockReflection436.ReceiptGoalMarker
import OrdinalAnalysisAdaptersPAClockReflection436.FixedGroundScope
import PALogic.PRScope
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]

theorem goalScope (x:Nat)(h:x∈templatePA.freeVars):x=0:=by
  rw [goalShape] at h
  simp only [Form.ex,Form.freeVars,List.mem_filter,bne_iff_ne] at h
  have neN:=h.2
  have neZ:=h.1.2
  obtain out|⟨i,hi⟩:=compile_scope goalGraphPR goalArgs (.num 1) x h.1.1
  · simp [Term.num,Term.vars] at out
  · revert hi
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>l.elim0) k) j) i
    · intro hi
      have :x=goalZ:=by simpa [goalArgs,Term.vars] using hi
      exact False.elim (neZ this)
    · intro hi
      change x∈(Term.var goalN).vars at hi
      have :x=goalN:=by simpa [Term.vars] using hi
      exact False.elim (neN this)
    · intro hi;change x∈(Term.var 0).vars at hi;simpa [Term.vars] using hi

theorem goalInstance (f:M):
    G (at1 templateCodePR f)=groundCode templatePA (put 0 f Z):=by
  have h:=groundOneFree (lit (formCode templatePA)) (put 0 f Z) f (fixedHeight _) (fun j hj=>fixedFreeAbsent templatePA j (fun x hx=>by rw [goalScope x hx];exact hj))
    (by unfold put;rw [setDynExactPRA,ite_eq_left (show (Z:M)=lit 0 from rfl)])
  unfold groundCode
  rw [h]
  unfold templateCodePR at1
  rw [pairE,sndPair]
  change at1 instanceRawPR f=_
  unfold instanceRawPR at1 groundSub
  rw [twoE,pairE,constE,constE]
  change at2 formSubPR (lit (formCode templatePA)) (pairN Z (at1 numRawPR f))=_
  rw [numRawModel]

def goalStart (f:M):M:=Signed.rawPos (G (at1 templateCodePR f))
def goalAfterN (f n:M):M:=signedGround true (.ex goalZ goalGraph) (put goalN n (put 0 f Z))
def goalBeforeZ (f n:M):M:=signedGround false (.all goalZ (.neg goalGraph)) (put goalN n (put 0 f Z))
def goalAfterZ (f n z:M):M:=signedGround false (.neg goalGraph) (goalEnv f n z)
def goalLiteral (f n z:M):M:=signedGround true goalGraph (goalEnv f n z)

theorem goalStartExact (f n:M):childOf (goalStart f) n=goalAfterN f n:=by
  unfold goalStart goalAfterN
  rw [goalInstance]
  change childOf (signedGround true templatePA (put 0 f Z)) n=_
  rw [goalShape]
  exact childOfUnary _ _ _ 3 (by decide) (by decide) (allPosLocal _ _ _ _)
theorem goalNegExact (f n i:M):childOf (goalAfterN f n) i=goalBeforeZ f n:=by
  exact childOfUnary _ _ _ 5 (by decide) (by decide) (negLocal true _ _ _)
theorem goalWitnessExact (f n z:M):childOf (goalBeforeZ f n) z=goalAfterZ f n z:=by
  exact childOfUnary _ _ _ 4 (by decide) (by decide) (allNegLocal _ _ _ _)
theorem goalFinishExact (f n z i:M):childOf (goalAfterZ f n z) i=goalLiteral f n z:=by
  exact childOfUnary _ _ _ 5 (by decide) (by decide) (negLocal false _ _ _)
theorem goalMarkerLiteral (f n z:M):
    at1 (markLiteralPR goalRows) (mark (row goalPlan 0) (goalEnv f n z))=goalLiteral f n z:=by
  unfold goalRows
  have nd:((rows goalPlan 0).map Row.label).Nodup:=by rw [rowLabels];exact List.nodup_range'
  rw [markLiteralAt _ nd _ (rootMem _ _)]
  rfl
#print axioms goalInstance
#print axioms goalStartExact
#print axioms goalFinishExact
#print axioms goalMarkerLiteral
end PALogic.Spec.PA.Signed.FalsePlan
