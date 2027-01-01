import OrdinalAnalysisAdaptersACA0WOP436.OmegaGraphRange

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.CodedOmega L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.Arithmetized.Trajectory
open PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

theorem numericSingletonScope {r:Relation 1}{k:Nat}(h:k∈(r.compile (fun _=>.var 1)).freeNumVars):k=1:=by
  obtain ⟨j,hj⟩:=compile_numScope r _ k h
  simpa [Term.vars] using hj

theorem numericPairScope {r:Relation 2}{k:Nat}(h:k∈(r.compile (Fin.cases (.var 2) (fun _=>.var 1))).freeNumVars):k=1∨k=2:=by
  obtain ⟨j,hj⟩:=compile_numScope r _ k h
  revert hj
  refine Fin.cases ?_ (fun j=>?_) j
  · intro h;exact Or.inr (by simpa [Term.vars] using h)
  · intro h;exact Or.inl (by simpa [Term.vars] using h)

def rawBadFor (X:Nat)(dom cmp:L2.Form):L2.Form :=
  .and (rawTotal X) (.and (rawSingle X)
    (.and (.all0 0 (.all0 1 (.imp (rawG X 0 1) dom)))
      (.all0 0 (.all0 1 (.all0 2 (.imp (rawG X 0 1) (.imp (rawNext X) cmp)))))))

theorem rawBadForNum (X k:Nat)(dom cmp:L2.Form)
    (hd:k∈dom.freeNumVars→k=1)(hc:k∈cmp.freeNumVars→k=1∨k=2):
    k∉(rawBadFor X dom cmp).freeNumVars:=by
  simp [rawBadFor,rawTotal,rawSingle,rawG,rawNext,graphMember,pairFormula,L2.Form.ex0,L2.Form.and,L2.Form.freeNumVars,Term.vars]
  tauto

theorem rawBadNum (X k:Nat):k∉(rawBad X).freeNumVars:=
  rawBadForNum X k powDom powLess (numericSingletonScope (r:=validWord)) (numericPairScope (r:=wordLess))

theorem sourceWONum (k:Nat):k∉(wellOrderFormula inDom inLess).freeNumVars:=
  rawBadForNum 0 k inDom inLess (numericSingletonScope (r:=inD (.proj 0))) (numericPairScope (r:=lessX (.proj 0) (.proj 1)))

end L2Logic.OmegaExponent
