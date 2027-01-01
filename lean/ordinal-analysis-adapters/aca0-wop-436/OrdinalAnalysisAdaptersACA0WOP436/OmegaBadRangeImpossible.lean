import OrdinalAnalysisAdaptersACA0WOP436.OmegaInitialClass
import OrdinalAnalysisAdaptersACA0WOP436.RelationSetScope

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.CodedOmega L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.Arithmetized.Trajectory
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

theorem badBoundScope (A:Nat)(nz:A≠0):0∉(badBound A).setNames := by
  simp [badBound,badClass,classNoLeast,classDescBody,boundedClass,classValid,classPrefix,classLong,classHead,
    prefixEq,prefixBody,wordLess,properPrefix,firstDifference,validWord,orR,leX,inD,lessX,ltR,eqR,setNames]
  exact Ne.symm nz

theorem baseDomScope : 0∉baseDom.setNames := by decide
theorem baseCmpScope : 0∉baseCmp.setNames := by decide

theorem badBoundTransfer (A:Nat):D T Γ ((domainTransfer (badBound A) baseDom).compile Fin.elim0) := by
  apply allCompileIntroFresh _ _ []
  intro e _ _ _
  have eq:(Fin.cases (.var e) Fin.elim0:Fin 1→Term)=(fun _=>.var e):=by funext j;exact Fin.cases rfl (fun z=>Fin.elim0 z) j
  rw [eq]
  apply introImp
  let Δ:=Γ++[(badBound A).compile (fun _=>.var e)]
  have h:D T Δ ((badBound A).compile (fun _=>.var e)):=hyp (by simp [Δ])
  exact (memCompileValue (.proj 0) (fun _=>.var e) 1 (.var e) (eqRefl _)).mpr (badBoundDomain A (.var e) h)

theorem badRangeImpossible (A:Nat)(goal:L2.Form)(nz:A≠0)
    (lin:D T Γ linearF)
    (wo:D T Γ (wellOrderFormula inDom inLess))
    (bad:D T Γ ((badRange A).compile Fin.elim0))
    (ctxNum:∀ k<3,∀ f∈Γ,k∉f.freeNumVars)
    (ctxSet:∀ f∈Γ,0∉f.freeSetVars):
    D T Γ goal := by
  have init:=initialBadBound A lin bad
  apply existsCompileElimFresh (badBound A) Fin.elim0 goal init [0,1,2,3]
  intro e fresh _ _ _
  have eq:(Fin.cases (.var e) Fin.elim0:Fin 1→Term)=(fun _=>.var e):=by funext j;exact Fin.cases rfl (fun z=>Fin.elim0 z) j
  rw [eq]
  let Δ:=Γ++[(badBound A).compile (fun _=>.var e)]
  have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have h:D T Δ ((badBound A).compile (fun _=>.var e)):=hyp (by simp [Δ])
  have num:∀ k<3,k∉(Term.var e).vars:=by
    intro k hk hv
    have eql:k=e:=by simpa [Term.vars] using hv
    have cases:e=0∨e=1∨e=2:=by omega
    rcases cases with h|h|h <;> simp [h] at fresh
  have cn:∀ k<3,∀ f∈Δ,k∉f.freeNumVars:=by
    intro k hk f hf
    rcases List.mem_append.mp hf with hf|hf
    · exact ctxNum k hk f hf
    · have eq':f=(badBound A).compile (fun _=>.var e):=by simpa using hf
      subst f
      intro hv
      obtain ⟨i,hi⟩:=compile_numScope (badBound A) (fun _=>.var e) k hv
      exact num k hk hi
  have cs:∀ f∈Δ,0∉f.freeSetVars:=by
    intro f hf
    rcases List.mem_append.mp hf with hf|hf
    · exact ctxSet f hf
    · have eq':f=(badBound A).compile (fun _=>.var e):=by simpa using hf
      subst f
      rw [compileSetNames]
      exact badBoundScope A nz
  have fr:3∉(Term.var e).vars:=by
    intro hv
    have eq':3=e:=by simpa [Term.vars] using hv
    subst e;simp at fresh
  have scope:0∉((endpointFiber (selected (smallerCandidate (badBound A) baseCmp)) (badBound A)).compile
        (Fin.cases (.var 3) (fun _=>.var e))).freeSetVars:=by
    rw [compileSetNames,endpointSetNames,selectedSetNames]
    simp [smallerCandidate,badBoundScope A nz,baseCmpScope]
  have out:0∉((minimumExists (badBound A) baseCmp).compile Fin.elim0).freeSetVars:=by
    rw [compileSetNames]
    simp [minimumExists,minimumBody,setNames,badBoundScope A nz,baseCmpScope]
  have cmpEq:(Fin.cases (.var 2) (fun _=>.var 1):Fin 2→Term)=v2 (.var 2) (.var 1):=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
  have wo':D T Δ (wellOrderFormula (baseDom.compile (fun _=>.var 1)) (baseCmp.compile (v2 (.var 2) (.var 1)))):=by
    have hw:=weaken wo ext
    unfold inDom inLess at hw
    rwa [cmpEq] at hw
  have m:=actualMinimum (badBound A) baseDom baseCmp (.var e) 3 wo' h (badBoundTransfer A)
    fr num cn scope cs out
  apply existsCompileElimFresh (minimumBody (badBound A) baseCmp) Fin.elim0 goal m []
  intro v _ _ _ _
  have ev:(Fin.cases (.var v) Fin.elim0:Fin 1→Term)=(fun _=>.var v):=by
    funext j;exact Fin.cases rfl (fun k=>Fin.elim0 k) j
  rw [ev]
  let Ψ:=Δ++[(minimumBody (badBound A) baseCmp).compile (fun _=>.var v)]
  have ex2:∀ f∈Γ,f∈Ψ:=fun f hf=>List.mem_append_left _ (ext f hf)
  exact minimumBadBoundImpossible A (.var v) goal (weaken lin ex2) (hyp (by simp))

#print axioms badRangeImpossible
end L2Logic.OmegaExponent
