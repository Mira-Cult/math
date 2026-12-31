import L2Logic.ACA0Context
import L2Logic.PAEmbedding

/-! Capture-free set renaming for arithmetical formulas. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA

theorem arithSafeSet (p:L2.Form)(X Y:Nat)(h:IsArith p):SafeSubst1 X Y p:=by
  induction p with
  | eq _ _=>trivial
  | lt _ _=>trivial
  | mem _ _=>trivial
  | imp p q ih jh=>exact ⟨ih h.1,jh h.2⟩
  | neg p ih=>exact ih h
  | all0 x p ih=>exact ih h
  | all1 x p ih=>exact False.elim h

theorem ofPASubstSet (p:PALogic.Spec.PA.Form)(X Y:Nat):
    (L2Logic.L2.ofPA p).subst1 X Y=L2Logic.L2.ofPA p:=by
  induction p <;> simp_all [L2Logic.L2.ofPA,L2.Form.subst1]

#print axioms arithSafeSet
#print axioms ofPASubstSet
end L2Logic.ACA0.Context
