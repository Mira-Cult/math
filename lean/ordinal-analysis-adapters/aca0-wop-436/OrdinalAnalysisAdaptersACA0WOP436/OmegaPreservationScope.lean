import OrdinalAnalysisAdaptersACA0WOP436.OmegaPreservationNumScope

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.CodedOmega L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.Arithmetized.Trajectory
open PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

theorem rawBadForArith (X:Nat)(dom cmp:L2.Form)(hd:IsArith dom)(hc:IsArith cmp):IsArith (rawBadFor X dom cmp):=by
  simp [rawBadFor,rawTotal,rawSingle,rawG,rawNext,graphMember,pairFormula,L2.Form.ex0,L2.Form.and,IsArith,hd,hc]

theorem rawBadArith (X:Nat):IsArith (rawBad X):=
  rawBadForArith X powDom powLess componentArithmetic.2.2.1 componentArithmetic.2.2.2.1

theorem rawBadForSets (X k:Nat)(dom cmp:L2.Form)(h:k≠X)(hd:k∉dom.freeSetVars)(hc:k∉cmp.freeSetVars):
    k∉(rawBadFor X dom cmp).freeSetVars:=by
  simp [rawBadFor,rawTotal,rawSingle,rawG,rawNext,graphMember,pairFormula,L2.Form.ex0,L2.Form.and,L2.Form.freeSetVars,h,hd,hc]

theorem rawBadSets (X k:Nat)(h:k≠X)(h1:k≠1)(h2:k≠2):k∉(rawBad X).freeSetVars:=by
  apply rawBadForSets X k powDom powLess h
  · unfold powDom;rw [compileSetNames]
    simp [validWord,orR,leX,inD,lessX,ltR,eqR,setNames,h1,h2]
  · unfold powLess;rw [compileSetNames]
    simp [wordLess,properPrefix,firstDifference,orR,lessX,ltR,eqR,setNames,h2]

theorem sourceWOSets (k:Nat)(h1:k≠1)(h2:k≠2):k∉(wellOrderFormula inDom inLess).freeSetVars:=by
  by_cases hk:k=0
  · subst k;simp [wellOrderFormula,L2.Form.freeSetVars]
  · have h: k∉(rawBadFor 0 inDom inLess).freeSetVars :=
      rawBadForSets 0 k inDom inLess hk (by unfold inDom;rw [compileSetNames];simp [inD,setNames,h1])
        (by unfold inLess;rw [compileSetNames];simp [lessX,setNames,h2])
    change k∉(.all1 0 (.neg (rawBadFor 0 inDom inLess)):L2.Form).freeSetVars
    simp [L2.Form.freeSetVars,h]
theorem linearSets (k:Nat)(h1:k≠1)(h2:k≠2):k∉linearF.freeSetVars:=by
  unfold linearF;rw [compileSetNames]
  simp [linearOrder,orR,inD,eqR,lessX,setNames,h1,h2]

theorem rangeSpecSet (X A x k:Nat)(hX:k≠X)(hA:k≠A):k∉(rangeSpec X A x).freeSetVars:=by
  unfold rangeSpec relationFiberSpec
  simp only [L2.Form.iff,L2.Form.and,L2.Form.freeSetVars]
  rw [show ((rangePredicate X).compile (Fin.cases (.var x) Fin.elim0)).freeSetVars=[X] from compileSetNames _ _]
  simp [hX,hA]

end L2Logic.OmegaExponent
