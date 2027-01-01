import OrdinalAnalysisAdaptersACA0WOP436.WellOrderChoice

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.Arithmetized.Trajectory
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.CodedOmega L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

def minimumBody (inv:Relation 1)(cmp:Relation 2) : Relation 1 :=
  .and inv (.all (.imp (inv.project (fun _=>0)) (.neg cmp)))

def minimumExists (inv:Relation 1)(cmp:Relation 2) : Relation 0 :=
  .ex (minimumBody inv cmp)

theorem smallerIntro (inv:Relation 1)(cmp:Relation 2)(a b:Term)
    (ib:D T Γ (inv.compile (fun _=>b)))
    (less:D T Γ (cmp.compile (v2 b a))):
    D T Γ ((smallerCandidate inv cmp).compile (v2 b a)) :=
  (under T Γ).and_intro ((projectRead inv (fun _=>0) (v2 b a)).mpr ib) less

theorem noMinimumCandidate (inv:Relation 1)(cmp:Relation 2)
    (none:D T Γ (.neg ((minimumExists inv cmp).compile Fin.elim0))):
    D T Γ ((candidateTotal (smallerCandidate inv cmp) inv).compile Fin.elim0) := by
  apply allCompileIntroFresh _ _ []
  intro av _ _ _
  let a:=Term.var av
  have ea:(Fin.cases a Fin.elim0:Fin 1→Term)=(fun _=>a):=by
    funext j;exact Fin.cases rfl (fun z=>Fin.elim0 z) j
  rw [ea]
  apply introImp
  let Δ:=Γ++[inv.compile (fun _=>a)]
  have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have ia:D T Δ (inv.compile (fun _=>a)):=hyp (by simp [Δ])
  let goal:=(Relation.ex (smallerCandidate inv cmp)).compile (fun _=>a)
  apply mp ((under T Δ).clavius goal)
  apply introImp
  let Ξ:=Δ++[L2.Form.neg goal]
  have ex2:∀ f∈Δ,f∈Ξ:=fun f hf=>List.mem_append_left _ hf
  have ng:D T Ξ (.neg goal):=hyp (by simp [Ξ])
  have least:D T Ξ ((minimumBody inv cmp).compile (fun _=>a)):=by
    apply (under T Ξ).and_intro (weaken ia ex2)
    apply allCompileIntroFresh _ _ []
    intro bv _ _ _
    let b:=Term.var bv
    have eb:(Fin.cases b (fun _=>a):Fin 2→Term)=v2 b a:=by
      funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
    rw [eb]
    apply introImp
    let Ω:=Ξ++[(inv.project (fun _=>0)).compile (v2 b a)]
    have ex3:∀ f∈Ξ,f∈Ω:=fun f hf=>List.mem_append_left _ hf
    have ib:D T Ω (inv.compile (fun _=>b)):=(projectRead inv (fun _=>0) (v2 b a)).mp (hyp (by simp [Ω]))
    have toGoal:D T Ω (.imp (cmp.compile (v2 b a)) goal):=by
      apply introImp
      let Φ:=Ω++[cmp.compile (v2 b a)]
      have ex4:∀ f∈Ω,f∈Φ:=fun f hf=>List.mem_append_left _ hf
      apply existsCompileIntro (smallerCandidate inv cmp) (fun _=>a) b
      rw [eb]
      exact smallerIntro inv cmp a b (weaken ib ex4) (hyp (by simp))
    exact mp ((under T Ω).contrapos toGoal) (weaken ng ex3)
  have exmin:D T Ξ ((minimumExists inv cmp).compile Fin.elim0):=by
    apply existsCompileIntro (minimumBody inv cmp) Fin.elim0 a
    rw [ea]
    exact least
  exact mp (mp ((under T Ξ).ex_falso _ _) (weaken none (fun f hf=>ex2 f (ext f hf)))) exmin

theorem actualMinimum (inv dom:Relation 1)(cmp:Relation 2)(s:Term)(x:Nat)
    (wo:D T Γ (wellOrderFormula (dom.compile (fun _=>.var 1)) (cmp.compile (v2 (.var 2) (.var 1)))))
    (start:D T Γ (inv.compile (fun _=>s)))
    (domain:D T Γ ((domainTransfer inv dom).compile Fin.elim0))
    (fresh:x∉s.vars)(freshNum:∀ k<3,k∉s.vars)
    (ctxNum:∀ k<3,∀ f∈Γ,k∉f.freeNumVars)
    (scope:0∉((endpointFiber (selected (smallerCandidate inv cmp)) inv).compile (Fin.cases (.var x) (fun _=>s))).freeSetVars)
    (ctxSet:∀ f∈Γ,0∉f.freeSetVars)
    (out:0∉((minimumExists inv cmp).compile Fin.elim0).freeSetVars):
    D T Γ ((minimumExists inv cmp).compile Fin.elim0) := by
  let goal := (minimumExists inv cmp).compile Fin.elim0
  apply mp ((under T Γ).clavius goal)
  apply introImp
  let Δ:=Γ++[.neg goal]
  have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have none:D T Δ (.neg goal):=hyp (by simp [Δ])
  have no:=noMinimumCandidate inv cmp none
  have cf:∀ k<3,∀ f∈Δ,k∉f.freeNumVars:=by
    intro k hk f hf
    rcases List.mem_append.mp hf with hf|hf
    · exact ctxNum k hk f hf
    · have e:f=.neg goal:=by simpa using hf
      subst f
      change k∉goal.freeNumVars
      unfold goal
      rw [closedNumerical];simp
  have cs:∀ f∈Δ,0∉f.freeSetVars:=by
    intro f hf
    rcases List.mem_append.mp hf with hf|hf
    · exact ctxSet f hf
    · have e:f=.neg goal:=by simpa using hf
      subst f
      exact out
  exact noMinimumImpossible cmp inv dom s x goal (weaken wo ext) no (weaken start ext)
    (weaken domain ext) fresh freshNum cf scope cs out

#print axioms noMinimumCandidate
#print axioms actualMinimum
end L2Logic.Arithmetized.Trajectory
