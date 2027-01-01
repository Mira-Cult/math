import OrdinalAnalysisAdaptersACA0WOP436.CodedGraphRead
import L2Logic.CodedWellOrder

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.Arithmetized.Trajectory
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.CodedOmega L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

def domainTransfer (inv dom:Relation 1) : Relation 0 := .all (.imp inv dom)
def stepTransfer (r cmp:Relation 2) : Relation 0 := .all (.all (.imp r (cmp.project (v2 1 0))))

theorem domainAt (inv dom:Relation 1)(a:Term)
    (d:D T Γ ((domainTransfer inv dom).compile Fin.elim0))
    (h:D T Γ (inv.compile (fun _=>a))):D T Γ (dom.compile (fun _=>a)):=by
  have e:=allCompileElim (.imp inv dom) Fin.elim0 a d
  have eq:(Fin.cases a Fin.elim0:Fin 1→Term)=(fun _=>a):=by
    funext i;exact Fin.cases rfl (fun z=>Fin.elim0 z) i
  rw [eq] at e
  exact mp e h

theorem stepAt (r cmp:Relation 2)(a b:Term)
    (d:D T Γ ((stepTransfer r cmp).compile Fin.elim0))
    (h:D T Γ (r.compile (v2 a b))):D T Γ (cmp.compile (v2 b a)):=by
  -- Outer binder b, inner binder a, because relation arguments are innermost first.
  have d1:=allCompileElim (.all (.imp r (cmp.project (v2 1 0)))) Fin.elim0 b d
  have eq:(Fin.cases b Fin.elim0:Fin 1→Term)=(fun _=>b):=by
    funext i;exact Fin.cases rfl (fun z=>Fin.elim0 z) i
  rw [eq] at d1
  have d2:=allCompileElim (.imp r (cmp.project (v2 1 0))) (fun _=>b) a d1
  have eq2:(Fin.cases a (fun _=>b):Fin 2→Term)=v2 a b:=by
    funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
  rw [eq2] at d2
  have p:=projectRead (T:=T) (Γ:=Γ) cmp (v2 (1:Fin 2) 0) (v2 a b)
  rw [mapV2] at p
  exact p.mp (mp d2 h)

theorem originalTotalGraph (r:Relation 2)(inv:Relation 1)(s:Term)(x:Nat)
    (spec:D T Γ (relationFiberSpec (endpointFiber r inv) (fun _=>s) 0 x))
    (fresh:x∉s.vars)
    (total:D T Γ ((totalStep r inv).compile Fin.elim0))
    (start:D T Γ (inv.compile (fun _=>s)))
    (ctx:∀ f∈Γ,0∉f.freeNumVars):
    D T Γ totalGraph := by
  unfold totalGraph
  apply gen0 _ ctx
  have ne:=graphTotalAt r inv s (.var 0) 0 x spec fresh total start
  apply existsCompileElimFresh (graphRowAt 0) (fun _=>.var 0) (.ex0 1 (g 0 1)) ne [3]
  intro a ha _ _ _
  have e:(Fin.cases (.var a) (fun _=>.var 0):Fin 2→Term)=v2 (.var a) (.var 0):=by
    funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
  rw [e]
  let Δ:=Γ++[(graphRowAt 0).compile (v2 (.var a) (.var 0))]
  have h:D T Δ ((graphRowAt 0).compile (v2 (.var a) (.var 0))):=hyp (by simp [Δ])
  have rr:=(rowAtRead 0 (.var 0) (.var a)).mp h
  have pa:D T Δ (graphMember 0 3 (.var 0) (.var a)) :=
    (codedGraphRead 0 3 (.var 0) (.var a) (by decide) (by
      intro h;have e:3=a:=by simpa [Term.vars] using h
      exact ha (by simp [←e]))).mpr rr
  have safe : SafeSubst0 1 (.var a) (g 0 1):=by
    apply safeVarOfNoBind
    simp [g,graphMember,pairFormula,L2.Form.and,L2.Form.ex0,boundNums]
    exact fun e=>ha (by simp [e])
  apply ex0Intro safe
  simpa [g,graphMember,pairFormula,L2.Form.and,L2.Form.ex0,L2.Form.subst0,Term.subst] using pa

theorem originalSingleGraph (r:Relation 2)(inv:Relation 1)(s:Term)(x:Nat)
    (spec:D T Γ (relationFiberSpec (endpointFiber r inv) (fun _=>s) 0 x))
    (fresh:x∉s.vars)(fn:D T Γ ((functional r).compile Fin.elim0))
    (ctx:∀ k<3,∀ f∈Γ,k∉f.freeNumVars):
    D T Γ singleGraph := by
  unfold singleGraph
  apply gen0 _ (ctx 0 (by decide))
  apply gen0 _ (ctx 1 (by decide))
  apply gen0 _ (ctx 2 (by decide))
  apply introImp
  apply introImp
  let Δ:=Γ++[g 0 1]++[g 0 2]
  have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ (List.mem_append_left _ hf)
  have h:D T Δ (g 0 1):=hyp (by simp [Δ])
  have k:D T Δ (g 0 2):=hyp (by simp [Δ])
  exact graphSingleAt r inv s (.var 0) (.var 1) (.var 2) 0 x (weaken spec ext) fresh (weaken fn ext)
    ((codedGraphRead 0 3 (.var 0) (.var 1) (by decide) (by decide)).mp h)
    ((codedGraphRead 0 3 (.var 0) (.var 2) (by decide) (by decide)).mp k)

theorem originalLegalGraph (r:Relation 2)(inv dom:Relation 1)(s:Term)(x:Nat)
    (spec:D T Γ (relationFiberSpec (endpointFiber r inv) (fun _=>s) 0 x))
    (fresh:x∉s.vars)
    (transfer:D T Γ ((domainTransfer inv dom).compile Fin.elim0))
    (ctx:∀ k<3,∀ f∈Γ,k∉f.freeNumVars):
    D T Γ (legalGraph (dom.compile (fun _=>.var 1))) := by
  unfold legalGraph
  apply gen0 _ (ctx 0 (by decide))
  apply gen0 _ (ctx 1 (by decide))
  apply introImp
  let Δ:=Γ++[g 0 1]
  have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have h:D T Δ (g 0 1):=hyp (by simp [Δ])
  have va:=graphInvariantAt r inv s (.var 0) (.var 1) 0 x (weaken spec ext) fresh
    ((codedGraphRead 0 3 (.var 0) (.var 1) (by decide) (by decide)).mp h)
  exact domainAt inv dom (.var 1) (weaken transfer ext) va

theorem originalDescendingGraph (r cmp:Relation 2)(inv:Relation 1)(s:Term)(x:Nat)
    (spec:D T Γ (relationFiberSpec (endpointFiber r inv) (fun _=>s) 0 x))
    (fresh:x∉s.vars)
    (fn:D T Γ ((functional r).compile Fin.elim0))
    (transfer:D T Γ ((stepTransfer r cmp).compile Fin.elim0))
    (ctx:∀ k<3,∀ f∈Γ,k∉f.freeNumVars):
    D T Γ (descendingGraph (cmp.compile (v2 (.var 2) (.var 1)))) := by
  unfold descendingGraph
  apply gen0 _ (ctx 0 (by decide))
  apply gen0 _ (ctx 1 (by decide))
  apply gen0 _ (ctx 2 (by decide))
  apply introImp
  apply introImp
  let Δ:=Γ++[g 0 1]++[gNext]
  have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ (List.mem_append_left _ hf)
  have h:D T Δ (g 0 1):=hyp (by simp [Δ])
  have k:D T Δ gNext:=hyp (by simp [Δ])
  have edge:=graphStepAt r inv s (.var 0) (.var 1) (.var 2) 0 x (weaken spec ext) fresh (weaken fn ext)
    ((codedGraphRead 0 3 (.var 0) (.var 1) (by decide) (by decide)).mp h)
    ((codedGraphRead 0 3 (.succ (.var 0)) (.var 2) (by decide) (by decide)).mp k)
  exact stepAt r cmp (.var 1) (.var 2) (weaken transfer ext) edge

theorem originalBadGraph (r cmp:Relation 2)(inv dom:Relation 1)(s:Term)(x:Nat)
    (spec:D T Γ (relationFiberSpec (endpointFiber r inv) (fun _=>s) 0 x))
    (fresh:x∉s.vars)
    (total:D T Γ ((totalStep r inv).compile Fin.elim0))(fn:D T Γ ((functional r).compile Fin.elim0))
    (start:D T Γ (inv.compile (fun _=>s)))
    (domain:D T Γ ((domainTransfer inv dom).compile Fin.elim0))
    (step:D T Γ ((stepTransfer r cmp).compile Fin.elim0))
    (ctx:∀ k<3,∀ f∈Γ,k∉f.freeNumVars):
    D T Γ (badGraph (dom.compile (fun _=>.var 1)) (cmp.compile (v2 (.var 2) (.var 1)))) := by
  exact (under T Γ).and_intro (originalTotalGraph r inv s x spec fresh total start (ctx 0 (by decide)))
    ((under T Γ).and_intro (originalSingleGraph r inv s x spec fresh fn ctx)
      ((under T Γ).and_intro (originalLegalGraph r inv dom s x spec fresh domain ctx)
         (originalDescendingGraph r cmp inv s x spec fresh fn step ctx)))

#print axioms originalBadGraph
end L2Logic.Arithmetized.Trajectory
