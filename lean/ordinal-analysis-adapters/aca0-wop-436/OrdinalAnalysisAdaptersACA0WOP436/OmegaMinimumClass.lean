import OrdinalAnalysisAdaptersACA0WOP436.OmegaLowerClass

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.Arithmetized.Trajectory
open L2Logic.CodedOmega.Literal.L2Transfer
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
open ParameterFreeReaders.PackedWords
open WordModel
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

def baseDom : Relation 1 := inD (.proj 0)
def baseCmp : Relation 2 := lessX (.proj 0) (.proj 1)

theorem minimumReject (inv:Relation 1)(cmp:Relation 2)(e f:Term)
    (min:D T Γ ((minimumBody inv cmp).compile (fun _=>e)))
    (hf:D T Γ (inv.compile (fun _=>f))):
    D T Γ (.neg (cmp.compile (v2 f e))) := by
  have all:D T Γ ((Relation.all (.imp (inv.project (fun _=>0)) (.neg cmp))).compile (fun _=>e)):=
    mp ((under T Γ).and_right _ _) min
  have h:=allCompileElim (.imp (inv.project (fun _=>0)) (.neg cmp)) (fun _=>e) f all
  have eq:(Fin.cases f (fun _=>e):Fin 2→Term)=v2 f e:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
  rw [eq] at h
  exact mp h ((projectRead inv (fun _=>0) (v2 f e)).mpr hf)

theorem minimumMember (inv:Relation 1)(cmp:Relation 2)(e:Term)
    (min:D T Γ ((minimumBody inv cmp).compile (fun _=>e))):
    D T Γ (inv.compile (fun _=>e)) :=
  mp ((under T Γ).and_left _ _) min

theorem minimalClassHead (A:Nat)(w p k e n f:Term)
    (lin:D T Γ linearF)
    (min:D T Γ ((minimumBody (badBound A) baseCmp).compile (fun _=>e)))
    (bad:D T Γ ((badClass A).compile (v3 p k e)))
    (mem:D T Γ ((boundedClass A).compile (v4 w p k e)))
    (lw:D T Γ (graph lengthPR (fun _=>w) n))
    (hf:D T Γ (graph entryPR (v2 k w) f)):
    D T Γ (.eq f e) := by
  have live:=classLive A w p k e n lin bad mem lw
  have df:=validEntry w k n f (classValidWord A w p k e mem) lw hf live
  have de:=badBoundDomain A e (minimumMember (badBound A) baseCmp e min)
  have weak:=classHeadBound A w p k e n f mem lw hf live
  apply mp ((under T Γ).or_elim ((under T Γ).imp_id _) ?_) weak
  apply introImp
  let Δ:=Γ++[orderedPair f e]
  have ext:∀ g∈Γ,g∈Δ:=fun g hg=>List.mem_append_left _ hg
  have fe:D T Δ (orderedPair f e):=hyp (by simp [Δ])
  have badf:=badClassLower A w p k e f n (weaken lin ext) (weaken df ext) (weaken de ext)
    fe (weaken bad ext) (weaken mem ext) (weaken lw ext) (weaken hf ext)
  have bd:=badBoundIntro A p k f (weaken df ext) badf
  have reject:=minimumReject (badBound A) baseCmp e f (weaken min ext) bd
  exact mp (mp ((under T Δ).ex_falso _ _) reject) fe

def countCandidateBody (A:Nat):Relation 5 :=
  .and ((boundedClass A).project (v4 0 2 3 4))
    (.check (projectPR (graphValueCheck runEndProgram) (v4 1 0 3 4)))
def countCandidate (A:Nat):Relation 4 := .ex (countCandidateBody A)

def countLeastBody (A:Nat):Relation 4 :=
  .and (countCandidate A)
    (.all (.imp (ltR (.proj 0) (.proj 1)) (.neg ((countCandidate A).project (v4 0 2 3 4)))))

theorem countCandidateIntro (A:Nat)(w j p k e:Term)
    (mem:D T Γ ((boundedClass A).compile (v4 w p k e)))
    (run:D T Γ (graph runEndProgram (v3 w k e) j)):
    D T Γ ((countCandidate A).compile (v4 j p k e)) := by
  apply existsCompileIntro (countCandidateBody A) (v4 j p k e) w
  have eq:(Fin.cases w (v4 j p k e):Fin 5→Term)=v5 w j p k e:=by
    funext i;exact Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.cases rfl (fun t=>Fin.elim0 t) u) z) q) l) i
  rw [eq]
  have pr:=projectRead (T:=T) (Γ:=Γ) (boundedClass A) (v4 (0:Fin 5) 2 3 4) (v5 w j p k e)
  have ep:(fun i=>v5 w j p k e (v4 (0:Fin 5) 2 3 4 i))=v4 w p k e:=by
    funext i;exact Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.elim0 u) z) q) l) i
  rw [ep] at pr
  have gr:=projectGraphRead (T:=T) (Γ:=Γ) (graphValueCheck runEndProgram)
    (v4 (1:Fin 5) 0 3 4) (v5 w j p k e) (.num 1)
  have eg:(fun i=>v5 w j p k e (v4 (1:Fin 5) 0 3 4 i))=v4 j w k e:=by
    funext i;exact Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.elim0 u) z) q) l) i
  rw [eg] at gr
  exact (under T Γ).and_intro (pr.mpr mem) (gr.mpr ((graphValueCheckRead runEndProgram (v3 w k e) j).mp run))

theorem withCountCandidate (A:Nat)(j p k e:Term)(goal:L2.Form)
    (h:D T Γ ((countCandidate A).compile (v4 j p k e)))
    (branch:∀ (Δ:List L2.Form)(w:Term),(∀ f∈Γ,f∈Δ)→
      D T Δ ((boundedClass A).compile (v4 w p k e))→
      D T Δ (graph runEndProgram (v3 w k e) j)→D T Δ goal):D T Γ goal:=by
  apply existsCompileElimFresh (countCandidateBody A) (v4 j p k e) goal h []
  intro w _ _ _ _
  have eq:(Fin.cases (.var w) (v4 j p k e):Fin 5→Term)=v5 (.var w) j p k e:=by
    funext i;exact Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.cases rfl (fun t=>Fin.elim0 t) u) z) q) l) i
  rw [eq]
  let Δ:=Γ++[(countCandidateBody A).compile (v5 (.var w) j p k e)]
  have d:D T Δ ((countCandidateBody A).compile (v5 (.var w) j p k e)):=hyp (by simp [Δ])
  have pr:=projectRead (T:=T) (Γ:=Δ) (boundedClass A) (v4 (0:Fin 5) 2 3 4) (v5 (.var w) j p k e)
  have ep:(fun i=>v5 (.var w) j p k e (v4 (0:Fin 5) 2 3 4 i))=v4 (.var w) p k e:=by
    funext i;exact Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.elim0 u) z) q) l) i
  rw [ep] at pr
  have gr:=projectGraphRead (T:=T) (Γ:=Δ) (graphValueCheck runEndProgram)
    (v4 (1:Fin 5) 0 3 4) (v5 (.var w) j p k e) (.num 1)
  have eg:(fun i=>v5 (.var w) j p k e (v4 (1:Fin 5) 0 3 4 i))=v4 j (.var w) k e:=by
    funext i;exact Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.elim0 u) z) q) l) i
  rw [eg] at gr
  exact branch Δ (.var w) (fun f hf=>List.mem_append_left _ hf)
    (pr.mp (mp ((under T Δ).and_left _ _) d))
    ((graphValueCheckRead runEndProgram (v3 (.var w) k e) j).mpr (gr.mp (mp ((under T Δ).and_right _ _) d)))

theorem countRejectProjection (A:Nat)(i j p k e:Term):
    D T Γ (((countCandidate A).project (v4 0 2 3 4)).compile (v5 i j p k e))↔
    D T Γ ((countCandidate A).compile (v4 i p k e)) := by
  have h:=projectRead (T:=T) (Γ:=Γ) (countCandidate A) (v4 (0:Fin 5) 2 3 4) (v5 i j p k e)
  have eq:(fun x=>v5 i j p k e (v4 (0:Fin 5) 2 3 4 x))=v4 i p k e:=by
    funext x;exact Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.elim0 u) z) q) l) x
  rw [eq] at h
  exact h

theorem countLeastExists (A:Nat)(p k e:Term)(ne:D T Γ ((Relation.ex (countCandidate A)).compile (v3 p k e))):
    D T Γ ((Relation.ex (countLeastBody A)).compile (v3 p k e)) := by
  let goal:=(Relation.ex (countLeastBody A)).compile (v3 p k e)
  apply withLeastRelationWitness (countCandidate A) (v3 p k e) goal ne []
  intro Δ x y xy _ _ hx _ _ qy pp
  have ey:(Fin.cases (.var y) (v3 p k e):Fin 4→Term)=v4 (.var y) p k e:=by
    funext i;exact Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.elim0 u) z) q) l) i
  rw [ey] at qy
  apply existsCompileIntro (countLeastBody A) (v3 p k e) (.var y)
  rw [ey]
  apply (under T Δ).and_intro qy
  let B:=L2.Form.imp (.lt (.var x) (.var y)) (.neg ((countCandidate A).compile (Fin.cases (.var x) (v3 p k e))))
  apply allCompileIntroFresh _ _ (boundNums B)
  intro z hz _ _
  have ez:(Fin.cases (.var z) (v4 (.var y) p k e):Fin 5→Term)=v5 (.var z) (.var y) p k e:=by
    funext i;exact Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.cases rfl (fun t=>Fin.cases rfl (fun u=>Fin.cases rfl (fun b=>Fin.elim0 b) u) t) q) l) i
  rw [ez]
  apply introImp
  let Ψ:=Δ++[(ltR (.proj 0) (.proj 1)).compile (v5 (.var z) (.var y) p k e)]
  have hlt:D T Ψ ((ltR (.proj 0) (.proj 1)).compile (v5 (.var z) (.var y) p k e)):=hyp (by simp [Ψ])
  have lt:=(ltFlagRead (.proj 0) (.proj 1) (v5 (.var z) (.var y) p k e) (.var z) (.var y) (eqRefl _) (eqRefl _)).mp hlt
  have nq:=leastRelationRejectAtVar (countCandidate A) (v3 p k e) x y z xy hx hz
    (weaken pp (fun _ hf=>List.mem_append_left _ hf)) lt
  have ez':(Fin.cases (.var z) (v3 p k e):Fin 4→Term)=v4 (.var z) p k e:=by
    funext i;exact Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.cases rfl (fun t=>Fin.cases rfl (fun u=>Fin.elim0 u) t) q) l) i
  rw [ez'] at nq
  apply mp ((under T Ψ).contrapos ?_) nq
  apply introImp
  exact (countRejectProjection A (.var z) (.var y) p k e).mp (hyp (by simp))

theorem countAtLeast (A:Nat)(j i p k e w:Term)
    (min:D T Γ ((countLeastBody A).compile (v4 j p k e)))
    (mem:D T Γ ((boundedClass A).compile (v4 w p k e)))
    (run:D T Γ (graph runEndProgram (v3 w k e) i)):
    D T Γ (.neg (.lt i j)) := by
  let P:Relation 5:=.imp (ltR (.proj 0) (.proj 1)) (.neg ((countCandidate A).project (v4 0 2 3 4)))
  have all:D T Γ ((Relation.all P).compile (v4 j p k e)):=mp ((under T Γ).and_right _ _) min
  have h:=allCompileElim P (v4 j p k e) i all
  have eq:(Fin.cases i (v4 j p k e):Fin 5→Term)=v5 i j p k e:=by
    funext x;exact Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.cases rfl (fun t=>Fin.elim0 t) u) z) q) l) x
  rw [eq] at h
  have ca:=countCandidateIntro A w i p k e mem run
  have can:=(countRejectProjection A i j p k e).mpr ca
  have nn:=mp ((under T Γ).dni _) can
  have nlt:=mp ((under T Γ).contrapos h) nn
  apply mp ((under T Γ).contrapos ?_) nlt
  apply introImp
  let Δ:=Γ++[L2.Form.lt i j]
  exact (ltFlagRead (.proj 0) (.proj 1) (v5 i j p k e) i j (eqRefl _) (eqRefl _)).mpr (hyp (by simp))

#print axioms minimalClassHead
#print axioms countLeastExists
#print axioms countAtLeast
end L2Logic.OmegaExponent
