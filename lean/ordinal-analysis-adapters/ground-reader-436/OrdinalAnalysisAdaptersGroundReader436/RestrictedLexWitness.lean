import OrdinalAnalysisAdaptersGroundReader436.RestrictedTupleMinimum
import L2Logic.AlphaSubstitution
/-! Literal witness substitution and finite lexicographic minimality
helpers; no semantic completeness argument is used. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace L2Logic.RCA0.Least.TupleRows
open L2Logic.L2 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.RCA0.Least (project firstAt)
open L2Logic.ACA0.Context (boundNums boundNums_subst substNumFresh substNumSelf formSubstCommute safeVarOfNoBind)
open PALogic.Spec.PA (Term)
open PALogic.PAControls (term_subst_of_not_mem)

theorem termVarChain (t : Term) (x y z : Nat) (_xy : x≠y) (fresh : y∉t.vars) :
    (t.subst x (v y)).subst y (v z) = t.subst x (v z) := by
  induction t with
  | var a =>
    have ay : a≠y := by simpa [Term.vars,eq_comm] using fresh
    by_cases e : a=x
    · simp [Term.subst,v,e]
    · simp [Term.subst,v,e,ay]
  | zero => rfl
  | succ t ih => simp [Term.subst,Term.vars] at fresh ⊢; exact ih fresh
  | add t u ih jh =>
    simp only [Term.vars,List.mem_append,not_or] at fresh
    simp [Term.subst,ih fresh.1,jh fresh.2]
  | mul t u ih jh =>
    simp only [Term.vars,List.mem_append,not_or] at fresh
    simp [Term.subst,ih fresh.1,jh fresh.2]

theorem formVarChain (p : Form) (x y z : Nat) (xy : x≠y)
    (fresh : y∉p.freeNumVars) (nb : y∉boundNums p) :
    (p.subst0 x (v y)).subst0 y (v z)=p.subst0 x (v z) := by
  induction p with
  | eq t u => simp [Form.subst0,Form.freeNumVars,List.mem_append,not_or] at fresh ⊢
              exact ⟨termVarChain _ _ _ _ xy fresh.1,termVarChain _ _ _ _ xy fresh.2⟩
  | lt t u => simp [Form.subst0,Form.freeNumVars,List.mem_append,not_or] at fresh ⊢
              exact ⟨termVarChain _ _ _ _ xy fresh.1,termVarChain _ _ _ _ xy fresh.2⟩
  | mem t X => simp [Form.subst0,Form.freeNumVars] at fresh ⊢; exact termVarChain _ _ _ _ xy fresh
  | imp p q ih jh =>
    simp only [Form.freeNumVars,boundNums,List.mem_append,not_or] at fresh nb
    simp [Form.subst0,ih fresh.1 nb.1,jh fresh.2 nb.2]
  | neg p ih => simp [Form.subst0,ih fresh nb]
  | all1 X p ih => simp [Form.subst0,ih fresh nb]
  | all0 w p ih =>
    simp only [boundNums,List.mem_cons,not_or] at nb
    have fresh' : y∉p.freeNumVars := by
      intro h; exact fresh (by simp [Form.freeNumVars,h,nb.1])
    by_cases e : w=x
    · subst w
      simp [Form.subst0,xy,substNumFresh _ _ _ fresh']
    · simp [Form.subst0,e,Ne.symm nb.1,ih fresh' nb.2]

theorem firstAtReject {Γ : List Form} (a : Form) (x y : Nat)
    (hx : 5<x) (_hy : 5<y)
    (free1 : 1∉a.freeNumVars) (free2 : 2∉a.freeNumVars)
    (bound1 : 1∉boundNums a) (bound2 : 2∉boundNums a)
    (boundY : y∉boundNums a)
    (first : D Γ (firstAt x a)) (smaller : D Γ (.lt (v y) (v x))) :
    D Γ (.neg (a.subst0 x (v y))) := by
  have first' := all0Elim first (v y) (safeVarOfNoBind _ _ _ (by
    simp [firstAt,L2Logic.ACA0.Context.indPrefix,boundNums,boundNums_subst,boundY]))
  have back1 := formVarChain a x 1 2 (by omega) free1 bound1
  have back2 := formVarChain a x 2 y (by omega) free2 bound2
  simp [firstAt,L2Logic.ACA0.Context.indPrefix,Form.subst0,Term.subst,v,show x≠2 by omega] at first'
  rw [back1,back2] at first'
  exact mp first' smaller
#print axioms formVarChain
#print axioms firstAtReject
end L2Logic.RCA0.Least.TupleRows
