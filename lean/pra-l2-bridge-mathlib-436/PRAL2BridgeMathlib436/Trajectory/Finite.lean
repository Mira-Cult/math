import PRAL2BridgeMathlib436.Trajectory.Formula

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
namespace L2Logic.Arithmetized.Trajectory
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.ModelArithmetic
open L2Logic.CodedOmega.Literal.L2Transfer
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem initialRead (w n s:Term):
    D T Γ (initial.compile (v3 w n s)) ↔ D T Γ (graph lookupLiteral (v2 w .zero) s) := by
  have h:=graphComposeInputs (T:=T) (Γ:=Γ) (graphValueCheck lookupLiteral)
    (v3 (.proj 2) (.proj 0) .zero) (v3 w n s) (v3 s w .zero) (.num 1)
    (fun j=>Fin.cases (eqRefl _) (fun k=>Fin.cases (eqRefl _) (fun l=>Fin.cases (eqRefl _) (fun z=>Fin.elim0 z) l) k) j)
  exact h.trans (graphValueCheckRead lookupLiteral (v2 w .zero) s).symm

theorem lastRead (inv:Relation 1)(w n s a:Term)(h:D T Γ (graph lookupLiteral (v2 w n) a)):
    D T Γ ((lastInvariant inv).compile (v3 w n s)) ↔ D T Γ (inv.compile (fun _=>a)) := by
  apply mapPRRead
  intro i
  exact (projectGraphRead lookupLiteral (v2 0 1) (v3 w n s) a).mpr h

theorem stepHistoryRead (r:Relation 2)(w n s:Term):
    D T Γ ((stepHistory r).compile (v3 w n s)) ↔ D T Γ ((steps r).compile (v2 w n)) :=
  by
    have h:=projectRead (T:=T) (Γ:=Γ) (steps r) (v2 (0:Fin 3) 1) (v3 w n s)
    have eq:(fun i=>v3 w n s (v2 (0:Fin 3) 1 i))=v2 w n:=mapV2 (v3 w n s) 0 1
    rw [eq] at h
    exact h

theorem historyIntro (r:Relation 2)(inv:Relation 1)(w n s a:Term)
    (init:D T Γ (graph lookupLiteral (v2 w .zero) s))
    (edges:D T Γ ((steps r).compile (v2 w n)))
    (last:D T Γ (graph lookupLiteral (v2 w n) a))
    (prf:D T Γ (inv.compile (fun _=>a))):
    D T Γ ((body r inv).compile (v3 w n s)) := by
  change D T Γ (.and (initial.compile (v3 w n s))
    (.and ((stepHistory r).compile (v3 w n s)) ((lastInvariant inv).compile (v3 w n s))))
  exact (under T Γ).and_intro ((initialRead w n s).mpr init)
    ((under T Γ).and_intro ((stepHistoryRead r w n s).mpr edges)
      ((lastRead inv w n s a last).mpr prf))

theorem historyInit (r:Relation 2)(inv:Relation 1)(w n s:Term)
    (h:D T Γ ((body r inv).compile (v3 w n s))):
    D T Γ (graph lookupLiteral (v2 w .zero) s) := by
  change D T Γ (.and (initial.compile (v3 w n s))
    (.and ((stepHistory r).compile (v3 w n s)) ((lastInvariant inv).compile (v3 w n s)))) at h
  exact (initialRead w n s).mp (mp ((under T Γ).and_left _ _) h)

theorem historyEdges (r:Relation 2)(inv:Relation 1)(w n s:Term)
    (h:D T Γ ((body r inv).compile (v3 w n s))):
    D T Γ ((steps r).compile (v2 w n)) := by
  change D T Γ (.and (initial.compile (v3 w n s))
    (.and ((stepHistory r).compile (v3 w n s)) ((lastInvariant inv).compile (v3 w n s)))) at h
  exact (stepHistoryRead r w n s).mp (mp ((under T Γ).and_left _ _) (mp ((under T Γ).and_right _ _) h))

theorem historyLast (r:Relation 2)(inv:Relation 1)(w n s a:Term)
    (h:D T Γ ((body r inv).compile (v3 w n s)))(last:D T Γ (graph lookupLiteral (v2 w n) a)):
    D T Γ (inv.compile (fun _=>a)) := by
  change D T Γ (.and (initial.compile (v3 w n s))
    (.and ((stepHistory r).compile (v3 w n s)) ((lastInvariant inv).compile (v3 w n s)))) at h
  exact (lastRead inv w n s a last).mp (mp ((under T Γ).and_right _ _) (mp ((under T Γ).and_right _ _) h))

theorem nextInv (r:Relation 2)(inv:Relation 1)(a b:Term)
    (h:D T Γ ((nextBody r inv).compile (v2 b a))):
    D T Γ (inv.compile (fun _=>b)) := by
  change D T Γ (.and ((inv.project (fun _=>0)).compile (v2 b a)) ((r.project (v2 1 0)).compile (v2 b a))) at h
  have e:=projectRead (T:=T) (Γ:=Γ) inv (fun _=>0) (v2 b a)
  exact e.mp (mp ((under T Γ).and_left _ _) h)

theorem nextEdge (r:Relation 2)(inv:Relation 1)(a b:Term)
    (h:D T Γ ((nextBody r inv).compile (v2 b a))):
    D T Γ (r.compile (v2 a b)) := by
  change D T Γ (.and ((inv.project (fun _=>0)).compile (v2 b a)) ((r.project (v2 1 0)).compile (v2 b a))) at h
  have e:=projectRead (T:=T) (Γ:=Γ) r (v2 (1:Fin 2) 0) (v2 b a)
  rw [mapV2] at e
  exact e.mp (mp ((under T Γ).and_right _ _) h)

theorem initialHistory (r:Relation 2)(inv:Relation 1)(s:Term)
    (start:D T Γ (inv.compile (fun _=>s))):
    D T Γ ((existsHistory r inv).compile (v2 .zero s)) := by
  let goal := (existsHistory r inv).compile (v2 .zero s)
  apply withGraphValue witnessPush (v3 .zero s .zero) goal []
  intro w _ up
  let Δ:=Γ++[graph witnessPush (v3 .zero s .zero) (.var w)]
  have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have g := updateLookupNew .zero s .zero (.var w) up
  apply existsCompileIntro (body r inv) (v2 .zero s) (.var w)
  exact historyIntro r inv (.var w) .zero s s g (stepsZero r _) g (weaken start ext)

theorem extendHistory (r:Relation 2)(inv:Relation 1)(w n s a b v:Term)
    (h:D T Γ ((body r inv).compile (v3 w n s)))
    (old:D T Γ (graph lookupLiteral (v2 w n) a))
    (up:D T Γ (graph witnessPush (v3 (.succ n) b w) v))
    (ab:D T Γ (r.compile (v2 a b)))
    (ib:D T Γ (inv.compile (fun _=>b))):
    D T Γ ((body r inv).compile (v3 v (.succ n) s)) := by
  have init := historyInit r inv w n s h
  have newInit := updateLookupOld (.succ n) b w v .zero s up init
    (liftPA (PALogic.PAControls.zero_lt_succ n))
  have newEdges := stepsAppend r w n a b v (historyEdges r inv w n s h) old up ab
  exact historyIntro r inv v (.succ n) s b newInit newEdges
    (updateLookupNew (.succ n) b w v up) ib

theorem nextAt (r:Relation 2)(inv:Relation 1)(a:Term)
    (total:D T Γ ((totalStep r inv).compile Fin.elim0))
    (ia:D T Γ (inv.compile (fun _=>a))):
    D T Γ ((Relation.ex (nextBody r inv)).compile (fun _=>a)) := by
  change D T Γ ((Relation.all (.imp inv (.ex (nextBody r inv)))).compile Fin.elim0) at total
  have tt:=allCompileElim (.imp inv (.ex (nextBody r inv))) Fin.elim0 a total
  have e:(Fin.cases a Fin.elim0 : Fin 1→Term)=(fun _=>a):=by
    funext j; exact Fin.cases rfl (fun z=>Fin.elim0 z) j
  rw [e] at tt
  change D T Γ (.imp (inv.compile (fun _=>a)) ((Relation.ex (nextBody r inv)).compile (fun _=>a))) at tt
  exact mp tt ia

theorem successorFromNext (r:Relation 2)(inv:Relation 1)(w n s a b:Term)
    (h:D T Γ ((body r inv).compile (v3 w n s)))
    (old:D T Γ (graph lookupLiteral (v2 w n) a))
    (step:D T Γ ((nextBody r inv).compile (v2 b a))):
    D T Γ ((existsHistory r inv).compile (v2 (.succ n) s)) := by
  let goal := (existsHistory r inv).compile (v2 (.succ n) s)
  have edge:=nextEdge r inv a b step
  have ib:=nextInv r inv a b step
  apply withGraphValue witnessPush (v3 (.succ n) b w) goal []
  intro v _ up
  let Ω:=Γ++[graph witnessPush (v3 (.succ n) b w) (.var v)]
  have ext:∀ f∈Γ,f∈Ω:=fun f hf=>List.mem_append_left _ hf
  apply existsCompileIntro (body r inv) (v2 (.succ n) s) (.var v)
  exact extendHistory r inv w n s a b (.var v)
    (weaken h ext) (weaken old ext) up (weaken edge ext) (weaken ib ext)

theorem successorFromValue (r:Relation 2)(inv:Relation 1)(w n s a:Term)
    (total:D T Γ ((totalStep r inv).compile Fin.elim0))
    (h:D T Γ ((body r inv).compile (v3 w n s)))
    (old:D T Γ (graph lookupLiteral (v2 w n) a)):
    D T Γ ((existsHistory r inv).compile (v2 (.succ n) s)) := by
  let goal := (existsHistory r inv).compile (v2 (.succ n) s)
  have nb := nextAt r inv a total (historyLast r inv w n s a h old)
  apply existsCompileElimFresh (nextBody r inv) (fun _=>a) goal nb []
  intro b _ _ _ _
  have eb:(Fin.cases (.var b) (fun _=>a) : Fin 2→Term)=v2 (.var b) a:=by
    funext j; exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
  rw [eb]
  let Θ:=Γ++[(nextBody r inv).compile (v2 (.var b) a)]
  have ex:∀ f∈Γ,f∈Θ:=fun f hf=>List.mem_append_left _ hf
  exact successorFromNext r inv w n s a (.var b) (weaken h ex) (weaken old ex) (hyp (by simp))

theorem successorFromHistory (r:Relation 2)(inv:Relation 1)(w n s:Term)
    (total:D T Γ ((totalStep r inv).compile Fin.elim0))
    (h:D T Γ ((body r inv).compile (v3 w n s))):
    D T Γ ((existsHistory r inv).compile (v2 (.succ n) s)) := by
  let goal := (existsHistory r inv).compile (v2 (.succ n) s)
  apply withGraphValue lookupLiteral (v2 w n) goal []
  intro a _ old
  let Ψ:=Γ++[graph lookupLiteral (v2 w n) (.var a)]
  have ext:∀ f∈Γ,f∈Ψ:=fun f hf=>List.mem_append_left _ hf
  exact successorFromValue r inv w n s (.var a) (weaken total ext) (weaken h ext) old

theorem successorHistory (r:Relation 2)(inv:Relation 1)(n s:Term)
    (total:D T Γ ((totalStep r inv).compile Fin.elim0))
    (hist:D T Γ ((existsHistory r inv).compile (v2 n s))):
    D T Γ ((existsHistory r inv).compile (v2 (.succ n) s)) := by
  let goal := (existsHistory r inv).compile (v2 (.succ n) s)
  apply existsCompileElimFresh (body r inv) (v2 n s) goal hist []
  intro w _ _ _ _
  have e:(Fin.cases (.var w) (v2 n s) : Fin 3→Term)=v3 (.var w) n s:=by
    funext j; exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.cases rfl (fun t=>Fin.elim0 t) z) k) j
  rw [e]
  let Δ:=Γ++[(body r inv).compile (v3 (.var w) n s)]
  have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  exact successorFromHistory r inv (.var w) n s (weaken total ext) (hyp (by simp))

/-- Actual object-ACA0 finite-trajectory existence for any arithmetic
transition total on the invariant, using original packed numeric words.
Only the local transition premise is supplied; induction/collection is proved. -/
theorem finiteHistory (r:Relation 2)(inv:Relation 1)(s:Term)
    (total:D T Γ ((totalStep r inv).compile Fin.elim0))
    (start:D T Γ (inv.compile (fun _=>s))):
    D T Γ ((Relation.all (existsHistory r inv)).compile (fun _=>s)) := by
  apply compileInduction (existsHistory r inv) (fun _=>s)
  · have e:(Fin.cases .zero (fun _=>s):Fin 2→Term)=v2 .zero s:=by
      funext j; exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
    rw [e]
    exact initialHistory r inv s start
  · intro n _ _
    have e (a:Term):(Fin.cases a (fun _=>s):Fin 2→Term)=v2 a s:=by
      funext j; exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
    rw [e,e]
    exact successorHistory r inv (.var n) s
      (weaken total (fun _ h=>List.mem_append_left _ h)) (hyp (by simp))

#print axioms finiteHistory
end L2Logic.Arithmetized.Trajectory
