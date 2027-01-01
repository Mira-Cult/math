import OrdinalAnalysisAdaptersPAClockReflection436.GoalMarkerRuntime
import OrdinalAnalysisAdaptersPAClockReflection436.GraphFalseCoefficient
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.Signed.Preproof (power3)
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

/-- q stores the original formula code and requested input. For the
unresolved goal nodes these two data are fixed by q. Graph markers carry
only the valuation necessary to check the selected literal. -/
def leGuard {k:Nat}(a b:PR k):PR k:=ltIf b a .zero (constant 1)
theorem leGuardExact {k:Nat}(a b:PR k)(v:Fin k→M):
    eval (leGuard a b) v=O↔eval a v≤ₚeval b v:=by
  unfold leGuard
  by_cases h:eval a v≤ₚeval b v
  · rw [ltIfNo _ _ _ _ _ h,constE];exact ⟨fun _=>h,fun _=>rfl⟩
  · rw [ltIfYes _ _ _ _ _ ((leOrLt _ _).resolve_left h),Equations.zero]
    exact ⟨fun z=>False.elim (Equations.nz _ z.symm),fun z=>False.elim (h z)⟩

def goalMarkGuardPR : PR 3:=
  let q:=PR.proj (0:Fin 3)
  let m:=PR.proj (1:Fin 3)
  let k:=PR.proj (2:Fin 3)
  let tag:=one first m
  let d:=one second m
  let f:=one entryF d
  let n:=one entryN d
  let z:=one entryZ d
  let graph:=bitAnd (one (markGuardPR goalRows) d) (two envBoundPR (one second d) k)
  let entry:=bitAnd (eqIf f (one first q) (constant 1) .zero)
    (bitAnd (eqIf n (one second q) (constant 1) .zero)
       (bitAnd (leGuard f k) (bitAnd (leGuard n k) (leGuard z k))))
  eqIf tag (constant 4) graph (ltIf tag (constant 4) entry .zero)

/-- Wrapper around literal Boolean conjunction, valid at every arity. -/
theorem bitAndEval {k:Nat}(p q:PR k)(v:Fin k→M):eval (bitAnd p q) v=O↔eval p v=O∧eval q v=O:=by
  unfold bitAnd;rw [eqIfE',constE,Equations.zero]
  change (if eval p v=O then eval q v else Z)=O↔_
  split <;> simp_all [show (Z:M)≠O from fun h=>Equations.nz _ h.symm]
theorem eqGuardEval {k:Nat}(a b:PR k)(v:Fin k→M):
    eval (eqIf a b (constant 1) .zero) v=O↔eval a v=eval b v:=by
  rw [eqIfE',constE,Equations.zero];change (if eval a v=eval b v then O else Z)=O↔_;split <;> simp_all [show (Z:M)≠O from fun h=>Equations.nz _ h.symm]

theorem goalMarkGuardExact (q m k:M):at3 goalMarkGuardPR q m k=O↔
    (F m=lit 4∧at1 (markGuardPR goalRows) (G m)=O∧EnvBound (G (G m)) k)∨
    (F m<ₚlit 4∧at1 entryF (G m)=F q∧at1 entryN (G m)=G q∧
      at1 entryF (G m)≤ₚk∧at1 entryN (G m)≤ₚk∧at1 entryZ (G m)≤ₚk):=by
  unfold at3 goalMarkGuardPR
  rw [eqIfE',constE]
  have cases:eval (one first (.proj 1)) (push q (push m (push k Fin.elim0)))=F m:=by rw [oneE,Equations.proj];rfl
  rw [cases]
  by_cases h:F m=lit 4
  · rw [ite_eq_left h]
    simp only [bitAndEval,oneE,twoE,Equations.proj,envBoundExact]
    have nh:¬(lit 4:M)<ₚlit 4:=by intro h;exact noSuccZ Z (lePred (lePred (lePred (lePred h))))
    simp only [h,true_and,nh,false_and,or_false]
    rfl
  · rw [ite_eq_right h]
    by_cases ht:F m<ₚlit 4
    · rw [ltIfYes _ _ _ _ _ (by rw [cases,constE];exact ht)]
      simp only [bitAndEval,eqGuardEval,leGuardExact,oneE,Equations.proj]
      simp only [h,ht,false_and,true_and,false_or]
      rfl
    · rw [ltIfNo _ _ _ _ _ (by rw [cases,constE];exact (leOrLt _ _).resolve_right ht),Equations.zero]
      simp [h,ht,show (Z:M)≠O from fun h=>Equations.nz _ h.symm]
#print axioms goalMarkGuardExact
end PALogic.Spec.PA.Signed.FalsePlan
