import OrdinalAnalysisAdaptersGoodsteinMathlib436.ClosedSourceDiagonal
import PALogic.PRScope
import L2Logic.PAEmbedding

/-! Choose the actual fixed primitive-recursive Goodstein zero test
using the canonical formula compiler, with its literal scope proof.
This closes the syntactic sentence premise, not the object theorem
that the coded omega-model sentence implies Goodstein termination. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation
open Aperture.Bridge

theorem closedZeroTestFormula :
    ∃ p:PALogic.Spec.PA.Form, (extraFormula p).freeNumVars=[] ∧
      ∀ a:PALogic.Spec.PA.Env,p.holds a↔run (a 0) (a 1)=0 := by
  obtain ⟨d,hd⟩:=Aperture.ComputabilityBridge.literalPR₂ runPR
  let ts:=v2 (PALogic.Spec.PA.Term.var 0) (.var 1)
  let p:=compile d ts .zero
  refine ⟨p,?_,?_⟩
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    rw [extraFormula,L2Logic.ofPA_freeNumVars] at hi
    have z:i∈p.freeVars ∧ i≠0 ∧ i≠1 := by
      simpa [totalityFormula,PALogic.Spec.PA.Form.ex,PALogic.Spec.PA.Form.freeVars, and_assoc] using hi
    rcases compile_scope d ts .zero i z.1 with h|h
    · simp [PALogic.Spec.PA.Term.vars] at h
    · obtain ⟨j,hj⟩:=h
      revert hj
      refine Fin.cases (motive:=fun j=>i∈(ts j).vars→False) ?_
        (fun k=>Fin.cases ?_ (fun t=>Fin.elim0 t) k) j
      · intro hj
        have e:i=0:=by simpa [ts,PALogic.Spec.PA.Term.vars] using hj
        exact z.2.1 e
      · intro hj
        have e:i=1:=by simpa [ts,PALogic.Spec.PA.Term.vars] using hj
        exact z.2.2 e
  · intro a
    unfold p
    rw [compileCorrect]
    have eq:(fun j=>(ts j).eval a)=cons (a 0) (cons (a 1) Fin.elim0):=by
      funext j
      exact Fin.cases rfl (fun k=>Fin.cases rfl (fun i=>Fin.elim0 i) k) j
    rw [eq]
    exact Iff.of_eq (congrArg (fun n=>n=0) (hd (a 0) (a 1)))

#print axioms closedZeroTestFormula
end OrdinalProperties.Goodstein.Coded
