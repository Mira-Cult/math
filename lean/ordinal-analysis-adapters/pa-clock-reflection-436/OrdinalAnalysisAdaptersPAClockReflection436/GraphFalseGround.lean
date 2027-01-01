import OrdinalAnalysisAdaptersPAClockReflection436.GraphFalseCompiler
import OrdinalAnalysisAdaptersPAClockReflection436.ClockHaltLiteralNorm
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def groundCode (p:Form)(e:M):M:=ground (lit (formCode p)) e
def signedGround (s:Bool)(p:Form)(e:M):M:=
  if s then Signed.rawPos (groundCode p e) else Signed.rawNeg (groundCode p e)
def signedGroundPR (s:Bool)(p:Form):PR 1:=
  if s then positivePR (groundPR (constant (formCode p)) (.proj 0))
  else negativePR (groundPR (constant (formCode p)) (.proj 0))
theorem signedGroundExact (s:Bool)(p:Form)(e:M):at1 (signedGroundPR s p) e=signedGround s p e:=by
  cases s <;> unfold signedGroundPR signedGround groundCode at1 <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,positivePR,negativePR,pairE,Equations.zero,constE,groundPrinter,Equations.proj,Signed.rawPos,Signed.rawNeg]
  all_goals rfl
theorem fixedHeight (p:Form):at1 formHeightPR (lit (formCode p):M)≠Z:=
  OrdinalAnalysis.PAReflection.Source.fixedFormHeight p
theorem fixedImp (a b:Form):(lit (formCode (.imp a b)):M)=rawImp (lit (formCode a)) (lit (formCode b)):=by
  rw [formCode,literalPair,literalPair]
theorem fixedNeg (a:Form):(lit (formCode (.neg a)):M)=PALogic.Spec.PA.NumericSyntax.Model.rawNeg (lit (formCode a)):=by
  rw [formCode,literalPair]
theorem fixedAll (x:Nat)(a:Form):(lit (formCode (.all x a)):M)=rawAll (lit x) (lit (formCode a)):=by
  rw [formCode,literalPair,literalPair]
theorem groundCodeImp (a b:Form)(e:M):groundCode (.imp a b) e=rawImp (groundCode a e) (groundCode b e):=by
  unfold groundCode;rw [fixedImp,groundImp _ _ _ (fixedHeight _) (fixedHeight _)]
theorem groundCodeNeg (a:Form)(e:M):groundCode (.neg a) e=PALogic.Spec.PA.NumericSyntax.Model.rawNeg (groundCode a e):=by
  unfold groundCode;rw [fixedNeg,groundNeg _ _ (fixedHeight _)]
theorem groundCodeAll (x:Nat)(a:Form)(e:M):groundCode (.all x a) e=rawAll (lit x) (groundExcept (lit (formCode a)) e (lit x)):=by
  unfold groundCode;rw [fixedAll,groundAll _ _ _ (fixedHeight _)]
theorem groundCodeInstance (x:Nat)(a:Form)(e i:M):
    instRaw (lit x) (groundExcept (lit (formCode a)) e (lit x)) i=groundCode a (put x i e):=by
  unfold instRaw groundCode put
  exact groundUpdate _ _ _ _ _ (fixedHeight _) (setDynExactPRA _ _ _)
theorem impPosLocal (a b:Form)(e i:M):
    principalM (signedGround true (.imp a b) e) i=pv 2 (signedGround false a e) (signedGround true b e):=by
  unfold signedGround; simp only [ite_true,ite_false,Bool.false_eq_true]
  rw [groundCodeImp]
  exact principalImpPos _ _ _
theorem impNegLocal (a b:Form)(e i:M):
    principalM (signedGround false (.imp a b) e) i=pv 1 (signedGround true a e) (signedGround false b e):=by
  unfold signedGround; simp only [ite_true,ite_false,Bool.false_eq_true]
  rw [groundCodeImp]
  exact principalImpNeg _ _ _
theorem negLocal (s:Bool)(a:Form)(e i:M):
    principalM (signedGround s (.neg a) e) i=pv 5 (signedGround (!s) a e) Z:=by
  cases s <;> unfold signedGround <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,groundCodeNeg]
  · exact principalNegNeg _ _
  · exact principalNegPos _ _
theorem allPosLocal (x:Nat)(a:Form)(e i:M):
    principalM (signedGround true (.all x a) e) i=pv 3 (signedGround true a (put x i e)) Z:=by
  unfold signedGround; simp only [ite_true,groundCodeAll]
  rw [principalAllPos,groundCodeInstance]
theorem allNegLocal (x:Nat)(a:Form)(e i:M):
    principalM (signedGround false (.all x a) e) i=pv 4 (signedGround false a (put x i e)) Z:=by
  unfold signedGround; simp only [Bool.false_eq_true,ite_false,groundCodeAll]
  rw [principalAllNeg,groundCodeInstance]
#print axioms allPosLocal
#print axioms allNegLocal
end PALogic.Spec.PA.Signed.FalsePlan
