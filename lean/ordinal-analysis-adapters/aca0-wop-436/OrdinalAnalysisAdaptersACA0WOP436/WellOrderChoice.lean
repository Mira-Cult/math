import OrdinalAnalysisAdaptersACA0WOP436.TrajectoryBadGraph

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.Arithmetized.Trajectory
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.CodedOmega L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

theorem noArithmeticDescent (r cmp:Relation 2)(inv dom:Relation 1)(s:Term)(x:Nat)(goal:L2.Form)
    (wo:D T Γ (wellOrderFormula (dom.compile (fun _=>.var 1)) (cmp.compile (v2 (.var 2) (.var 1)))))
    (total:D T Γ ((totalStep r inv).compile Fin.elim0))
    (fn:D T Γ ((functional r).compile Fin.elim0))
    (start:D T Γ (inv.compile (fun _=>s)))
    (domain:D T Γ ((domainTransfer inv dom).compile Fin.elim0))
    (step:D T Γ ((stepTransfer r cmp).compile Fin.elim0))
    (fresh:x∉s.vars)
    (freshNum:∀ k<3,k∉s.vars)
    (ctxNum:∀ k<3,∀ f∈Γ,k∉f.freeNumVars)
    (scope:0∉((endpointFiber r inv).compile (Fin.cases (.var x) (fun _=>s))).freeSetVars)
    (ctxSet:∀ f∈Γ,0∉f.freeSetVars)
    (goalSet:0∉goal.freeSetVars):
    D T Γ goal := by
  apply withTrajectoryGraph r inv s 0 x goal scope ctxSet goalSet
  let Δ:=Γ++[relationFiberSpec (endpointFiber r inv) (fun _=>s) 0 x]
  have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have spec:D T Δ (relationFiberSpec (endpointFiber r inv) (fun _=>s) 0 x):=hyp (by simp [Δ])
  have fr : ∀ k<3,∀ f∈Δ,k∉f.freeNumVars:=by
    intro k hk f hf
    rcases List.mem_append.mp hf with hf|hf
    · exact ctxNum k hk f hf
    · have e:f=relationFiberSpec (endpointFiber r inv) (fun _=>s) 0 x:=by simpa using hf
      subst f
      exact relationFiberFreshNumber (endpointFiber r inv) (fun _=>s) 0 x k (fun _=>freshNum k hk)
  have bad:=originalBadGraph r cmp inv dom s x spec fresh (weaken total ext) (weaken fn ext)
    (weaken start ext) (weaken domain ext) (weaken step ext) fr
  have no:=all1Self (weaken wo ext)
  exact mp (mp ((under T Δ).ex_falso _ _) no) bad

def smallerCandidate (inv:Relation 1)(cmp:Relation 2):Relation 2 :=
  .and (inv.project (fun _=>0)) cmp

theorem smallerMember (inv:Relation 1)(cmp:Relation 2)(a b:Term)
    (h:D T Γ ((smallerCandidate inv cmp).compile (v2 b a))):
    D T Γ (inv.compile (fun _=>b)) := by
  change D T Γ (.and ((inv.project (fun _=>0)).compile (v2 b a)) (cmp.compile (v2 b a))) at h
  exact (projectRead inv (fun _=>0) (v2 b a)).mp (mp ((under T Γ).and_left _ _) h)

theorem smallerLess (inv:Relation 1)(cmp:Relation 2)(a b:Term)
    (h:D T Γ ((smallerCandidate inv cmp).compile (v2 b a))):
    D T Γ (cmp.compile (v2 b a)) := by
  change D T Γ (.and ((inv.project (fun _=>0)).compile (v2 b a)) (cmp.compile (v2 b a))) at h
  exact mp ((under T Γ).and_right _ _) h

theorem smallerPreserves (inv:Relation 1)(cmp:Relation 2):
    D T Γ ((candidatePreservation (smallerCandidate inv cmp) inv).compile Fin.elim0):=by
  apply allCompileIntroFresh _ _ []
  intro av _ _ _
  let a:=Term.var av
  have ea:(Fin.cases a Fin.elim0:Fin 1→Term)=(fun _=>a):=by
    funext j;exact Fin.cases rfl (fun z=>Fin.elim0 z) j
  rw [ea]
  apply allCompileIntroFresh _ _ []
  intro bv _ _ _
  let b:=Term.var bv
  have eb:(Fin.cases b (fun _=>a):Fin 2→Term)=v2 b a:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
  rw [eb]
  apply introImp
  apply (projectRead inv (fun _=>0) (v2 b a)).mpr
  exact smallerMember inv cmp a b (hyp (by simp))

theorem smallerTransfer (inv:Relation 1)(cmp:Relation 2):
    D T Γ ((stepTransfer (selected (smallerCandidate inv cmp)) cmp).compile Fin.elim0):=by
  apply allCompileIntroFresh _ _ []
  intro bv _ _ _
  let b:=Term.var bv
  have eb:(Fin.cases b Fin.elim0:Fin 1→Term)=(fun _=>b):=by
    funext j;exact Fin.cases rfl (fun z=>Fin.elim0 z) j
  rw [eb]
  apply allCompileIntroFresh _ _ []
  intro av _ _ _
  let a:=Term.var av
  have ea:(Fin.cases a (fun _=>b):Fin 2→Term)=v2 a b:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
  rw [ea]
  apply introImp
  let Δ:=Γ++[(selected (smallerCandidate inv cmp)).compile (v2 a b)]
  have h:D T Δ ((selected (smallerCandidate inv cmp)).compile (v2 a b)):=hyp (by simp [Δ])
  have p:=projectRead (T:=T) (Γ:=Δ) cmp (v2 (1:Fin 2) 0) (v2 a b)
  rw [mapV2] at p
  exact p.mpr (smallerLess inv cmp a b (selectedCandidate (smallerCandidate inv cmp) a b h))

/-- The actual coded no-descending-graph sentence rules out an
arithmetically definable nonempty subset in which every element has a
strictly smaller member. No formation of a nonarithmetical set of
bad exponents is used. -/
theorem noMinimumImpossible (cmp:Relation 2)(inv dom:Relation 1)(s:Term)(x:Nat)(goal:L2.Form)
    (wo:D T Γ (wellOrderFormula (dom.compile (fun _=>.var 1)) (cmp.compile (v2 (.var 2) (.var 1)))))
    (no:D T Γ ((candidateTotal (smallerCandidate inv cmp) inv).compile Fin.elim0))
    (start:D T Γ (inv.compile (fun _=>s)))
    (domain:D T Γ ((domainTransfer inv dom).compile Fin.elim0))
    (fresh:x∉s.vars)(freshNum:∀ k<3,k∉s.vars)
    (ctxNum:∀ k<3,∀ f∈Γ,k∉f.freeNumVars)
    (scope:0∉((endpointFiber (selected (smallerCandidate inv cmp)) inv).compile (Fin.cases (.var x) (fun _=>s))).freeSetVars)
    (ctxSet:∀ f∈Γ,0∉f.freeSetVars)(goalSet:0∉goal.freeSetVars):
    D T Γ goal :=
  noArithmeticDescent _ cmp inv dom s x goal wo
    (selectedTotalStep _ inv no (smallerPreserves inv cmp)) (selectedFunctional _)
    start domain (smallerTransfer inv cmp) fresh freshNum ctxNum scope ctxSet goalSet

#print axioms noArithmeticDescent
#print axioms noMinimumImpossible
end L2Logic.Arithmetized.Trajectory
