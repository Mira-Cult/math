import OrdinalAnalysisAdaptersPAClockReflection436.MarkerCoverageStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.Signed
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
def Bit (x:M):Prop:=x=Z∨x=O
theorem eqGuardBit {k:Nat}(a b:PR k)(v:Fin k→M):Bit (eval (eqGuard a b) v):=by
  unfold eqGuard Bit
  rw [eqIfE',constE,Equations.zero]
  split
  · exact .inr rfl
  · exact .inl rfl
theorem bitNotBit {k:Nat}(a:PR k)(v:Fin k→M):Bit (eval (bitNot a) v):=by
  unfold bitNot Bit;rw [eqIfE',constE,Equations.zero]
  split
  · exact .inl rfl
  · exact .inr rfl
theorem bitAndBit {k:Nat}(a b:PR k)(v:Fin k→M)(h:Bit (eval b v)):Bit (eval (bitAnd a b) v):=by
  unfold bitAnd;rw [eqIfE',constE,Equations.zero]
  split
  · exact h
  · exact .inl rfl
theorem bitOrBit {k:Nat}(a b:PR k)(v:Fin k→M)(h:Bit (eval b v)):Bit (eval (bitOr a b) v):=by
  unfold bitOr;rw [eqIfE',constE]
  split
  · exact .inr rfl
  · exact h
theorem atomTruthBit (a e:M):Bit (at2 Identity.atomTruthPR a e):=by
  unfold Identity.atomTruthPR at2
  rw [chooseE]
  by_cases tag:F a=Z
  · rw [show eval (one first (.proj 0)) (push a (push e Fin.elim0))=F a by rw [oneE,Equations.proj];rfl,tag,condZ]
    rw [eqIfE',constE,Equations.zero]
    split
    · exact .inr rfl
    · exact .inl rfl
  · rw [show eval (one first (.proj 0)) (push a (push e Fin.elim0))=F a by rw [oneE,Equations.proj];rfl,condNZ tag]
    generalize e1:eval (two PALogic.Spec.PA.NumericSyntax.termEvalPR (one first (one second (.proj 0))) (.proj 1)) (push a (push e Fin.elim0))=u
    generalize e2:eval (two PALogic.Spec.PA.NumericSyntax.termEvalPR (one second (one second (.proj 0))) (.proj 1)) (push a (push e Fin.elim0))=v
    rcases leOrLt v u with h|h
    · rw [ltIfNo _ _ _ _ _ (by rw [e1,e2];exact h),Equations.zero]
      exact .inl rfl
    · rw [ltIfYes _ _ _ _ _ (by rw [e1,e2];exact h),constE]
      exact .inr rfl
theorem atomicMarkBit (a:M):Bit (at1 atomicMarkPR a):=by
  unfold atomicMarkPR at1
  apply bitAndBit
  apply bitOrBit
  apply bitAndBit
  rw [twoE,Equations.zero]
  exact atomTruthBit _ _
theorem cutChoiceBit (a:M):Bit (at1 cutChoicePR a):=by
  unfold cutChoicePR at1
  exact bitOrBit _ _ _ (atomicMarkBit a)
#print axioms cutChoiceBit
end PALogic.Spec.PA.Signed.FalsePlan
