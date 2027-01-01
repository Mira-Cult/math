import PRAL2BridgeMathlib436.Trajectory.CountableGraph

set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized.Trajectory
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

def graphRowAt (X:Nat) : Relation 2 := (graphRow X).project (v2 1 0)

theorem rowAtRead (X:Nat)(i a:Term):
    D T Γ ((graphRowAt X).compile (v2 a i)) ↔ D T Γ ((graphRow X).compile (v2 i a)) := by
  have h:=projectRead (T:=T) (Γ:=Γ) (graphRow X) (v2 (1:Fin 2) 0) (v2 a i)
  rw [mapV2] at h
  exact h

theorem graphTotalAt (r:Relation 2)(inv:Relation 1)(s i:Term)(X x:Nat)
    (spec:D T Γ (relationFiberSpec (endpointFiber r inv) (fun _=>s) X x))
    (fresh:x∉s.vars)
    (total:D T Γ ((totalStep r inv).compile Fin.elim0))
    (start:D T Γ (inv.compile (fun _=>s))):
    D T Γ ((Relation.ex (graphRowAt X)).compile (fun _=>i)) := by
  let goal:=(Relation.ex (graphRowAt X)).compile (fun _=>i)
  have ep:=endpointTotal r inv s i total start
  apply existsCompileElimFresh (endpoint r inv) (v2 i s) goal ep []
  intro a _ _ _ _
  have e:(Fin.cases (.var a) (v2 i s):Fin 3→Term)=v3 (.var a) i s:=by
    funext j; exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.elim0 u) z) k) j
  rw [e]
  let Δ:=Γ++[(endpoint r inv).compile (v3 (.var a) i s)]
  have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have h:D T Δ ((endpoint r inv).compile (v3 (.var a) i s)):=hyp (by simp [Δ])
  have row:=(graphRowRead r inv i (.var a) s X x (weaken spec ext) fresh).mpr h
  apply existsCompileIntro (graphRowAt X) (fun _=>i) (.var a)
  have ef:(Fin.cases (.var a) (fun _=>i):Fin 2→Term)=v2 (.var a) i:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
  rw [ef]
  exact (rowAtRead X i (.var a)).mpr row

theorem graphSingleAt (r:Relation 2)(inv:Relation 1)(s i a b:Term)(X x:Nat)
    (spec:D T Γ (relationFiberSpec (endpointFiber r inv) (fun _=>s) X x))
    (fresh:x∉s.vars)
    (fn:D T Γ ((functional r).compile Fin.elim0))
    (ha:D T Γ ((graphRow X).compile (v2 i a)))
    (hb:D T Γ ((graphRow X).compile (v2 i b))): D T Γ (.eq a b) :=
  endpointSingle r inv s i a b fn
    ((graphRowRead r inv i a s X x spec fresh).mp ha)
    ((graphRowRead r inv i b s X x spec fresh).mp hb)

theorem graphInvariantAt (r:Relation 2)(inv:Relation 1)(s i a:Term)(X x:Nat)
    (spec:D T Γ (relationFiberSpec (endpointFiber r inv) (fun _=>s) X x))
    (fresh:x∉s.vars)
    (ha:D T Γ ((graphRow X).compile (v2 i a))): D T Γ (inv.compile (fun _=>a)) :=
  endpointInvariant r inv s i a ((graphRowRead r inv i a s X x spec fresh).mp ha)

theorem graphStepAt (r:Relation 2)(inv:Relation 1)(s i a b:Term)(X x:Nat)
    (spec:D T Γ (relationFiberSpec (endpointFiber r inv) (fun _=>s) X x))
    (fresh:x∉s.vars)
    (fn:D T Γ ((functional r).compile Fin.elim0))
    (ha:D T Γ ((graphRow X).compile (v2 i a)))
    (hb:D T Γ ((graphRow X).compile (v2 (.succ i) b))): D T Γ (r.compile (v2 a b)) :=
  endpointStep r inv s i a b fn
    ((graphRowRead r inv i a s X x spec fresh).mp ha)
    ((graphRowRead r inv (.succ i) b s X x spec fresh).mp hb)

/-- Eliminate the actual comprehended graph using the original
second-order existential rule. This is an object-ACA0 proof transformer
for arithmetic deterministic iteration, not a semantic choice rule. -/
theorem withTrajectoryGraph (r:Relation 2)(inv:Relation 1)(s:Term)(X x:Nat)(goal:L2.Form)
    (fresh:X∉((endpointFiber r inv).compile (Fin.cases (.var x) (fun _=>s))).freeSetVars)
    (ctx:∀ f∈Γ,X∉f.freeSetVars)(out:X∉goal.freeSetVars)
    (branch:D T (Γ++[relationFiberSpec (endpointFiber r inv) (fun _=>s) X x]) goal):
    D T Γ goal :=
  ex1Elim (trajectoryComprehend r inv s X x fresh) branch ctx out

#print axioms graphTotalAt
#print axioms graphSingleAt
#print axioms graphInvariantAt
#print axioms graphStepAt
#print axioms withTrajectoryGraph
end L2Logic.Arithmetized.Trajectory
