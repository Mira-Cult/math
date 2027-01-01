import OrdinalAnalysisAdaptersACA0WOP436.OmegaRefinement

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.Arithmetized.Trajectory
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
open ParameterFreeReaders.PackedWords WordModel
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

theorem badClassHasCount (A:Nat)(p k e:Term)
    (bad:D T Γ ((badClass A).compile (v3 p k e))):
    D T Γ ((Relation.ex (countCandidate A)).compile (v3 p k e)) := by
  let goal:=(Relation.ex (countCandidate A)).compile (v3 p k e)
  apply existsCompileElimFresh (boundedClass A) (v3 p k e) goal (badClassMember A p k e bad) []
  intro w _ _ _ _
  have eq:(Fin.cases (.var w) (v3 p k e):Fin 4→Term)=v4 (.var w) p k e:=by
    funext i;exact Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.elim0 u) z) q) l) i
  rw [eq]
  let Δ:=Γ++[(boundedClass A).compile (v4 (.var w) p k e)]
  have h:D T Δ ((boundedClass A).compile (v4 (.var w) p k e)):=hyp (by simp [Δ])
  apply withGraphValue runEndProgram (v3 (.var w) k e) goal []
  intro j _ run
  apply existsCompileIntro (countCandidate A) (v3 p k e) (.var j)
  exact countCandidateIntro A (.var w) (.var j) p k e (weaken h (fun f hf=>List.mem_append_left _ hf)) run

theorem minimalBadClassImpossible (A:Nat)(p k e:Term)(goal:L2.Form)
    (lin:D T Γ linearF)
    (min:D T Γ ((minimumBody (badBound A) baseCmp).compile (fun _=>e)))
    (bad:D T Γ ((badClass A).compile (v3 p k e))):
    D T Γ goal := by
  have least:=countLeastExists A p k e (badClassHasCount A p k e bad)
  apply existsCompileElimFresh (countLeastBody A) (v3 p k e) goal least []
  intro j _ _ _ _
  have eq:(Fin.cases (.var j) (v3 p k e):Fin 4→Term)=v4 (.var j) p k e:=by
    funext i;exact Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.elim0 u) z) q) l) i
  rw [eq]
  let Δ:=Γ++[(countLeastBody A).compile (v4 (.var j) p k e)]
  have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have count:D T Δ ((countLeastBody A).compile (v4 (.var j) p k e)):=hyp (by simp [Δ])
  have cand:D T Δ ((countCandidate A).compile (v4 (.var j) p k e)):=mp ((under T Δ).and_left _ _) count
  apply withCountCandidate A (.var j) p k e goal cand
  intro Θ w ex2 mem run
  have ex3:∀ f∈Γ,f∈Θ:=fun f hf=>ex2 f (ext f hf)
  apply withGraphValue lengthPR (fun _=>w) goal []
  intro n _ lw
  let Ψ:=Θ++[graph lengthPR (fun _=>w) (.var n)]
  have ex4:∀ f∈Θ,f∈Ψ:=fun f hf=>List.mem_append_left _ hf
  apply withGraphValue entryPR (v2 (.var j) w) goal []
  intro f _ gf
  let Ω:=Ψ++[graph entryPR (v2 (.var j) w) (.var f)]
  have ex5:∀ g∈Ψ,g∈Ω:=fun g hg=>List.mem_append_left _ hg
  have ex6:∀ g∈Θ,g∈Ω:=fun g hg=>ex5 g (ex4 g hg)
  have ex7:∀ g∈Γ,g∈Ω:=fun g hg=>ex6 g (ex3 g hg)
  have ex8:∀ g∈Δ,g∈Ω:=fun g hg=>ex6 g (ex2 g hg)
  have lin':=weaken lin ex7
  have min':=weaken min ex7
  have bad':=weaken bad ex7
  have count':=weaken count ex8
  have mem':=weaken mem ex6
  have run':=weaken run ex6
  have lw':=weaken lw ex5
  have live:=leastRunLive A w p k e (.var j) (.var n) lin' min' bad' count' mem' lw' run'
  have klive:=classLive A w p k e (.var n) lin' bad' mem' lw'
  have kw:=minimalHeadGraph A w p k e (.var n) lin' min' bad' mem' lw'
  have valid:=classValidWord A w p k e mem'
  have fe:=runNextSmaller w k (.var j) (.var n) e (.var f) valid lw' run' kw gf klive live
  have df:=validEntry w (.var j) (.var n) (.var f) valid lw' gf live
  have ref:=refinedBadClass A w p k e (.var j) (.var f) (.var n) lin' min' bad' count' mem' lw' run' gf
  have bf:=badBoundIntro A w (.var j) (.var f) df ref
  have no:=minimumReject (badBound A) baseCmp e (.var f) min' bf
  exact mp (mp ((under T Ω).ex_falso _ goal) no) fe

theorem minimumBadBoundImpossible (A:Nat)(e:Term)(goal:L2.Form)
    (lin:D T Γ linearF)
    (min:D T Γ ((minimumBody (badBound A) baseCmp).compile (fun _=>e))):
    D T Γ goal := by
  apply withBoundBadClass A e goal (minimumMember _ _ _ min)
  intro Δ p k ex bad
  exact minimalBadClassImpossible A p k e goal (weaken lin ex) (weaken min ex) bad

#print axioms minimalBadClassImpossible
#print axioms minimumBadBoundImpossible
end L2Logic.OmegaExponent
