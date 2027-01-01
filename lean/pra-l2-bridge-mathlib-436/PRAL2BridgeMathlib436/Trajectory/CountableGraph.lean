import PRAL2BridgeMathlib436.Trajectory.Endpoint
import L2Logic.RelationComprehension
import L2Logic.RelationFiberScope

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.Arithmetized.Trajectory
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

def pairPR : PR 2 := pair (.proj 0) (.proj 1)

def graphRow (X:Nat):Relation 2 := .mem X pairPR

def endpointFiber (r:Relation 2)(inv:Relation 1):Relation 2 :=
  (endpoint r inv).mapPRInputs
    (v3 (projectPR second (fun _=>0)) (projectPR first (fun _=>0)) (.proj 1))

theorem pairFirst (a b z:Term)(h:D T Γ (graph pairPR (v2 a b) z)):
    D T Γ (graph first (fun _=>z) a) := by
  let ts:=v3 a b z
  let f:=projectedValueCheck (n:=3) pairPR (v2 0 1) 2
  let g:=projectedValueCheck (n:=3) first (fun _=>2) 0
  apply (projectedValueCheckRead first (fun _=>2) 0 ts).mp
  apply projectedRoster [f] g ?_ ts ?_
  · intro M _ _ xs h
    have hp:=(projectedValueCheckIff pairPR (v2 0 1) 2 xs).mp (h f (by simp))
    rw [mapV2] at hp
    change eval (pair (.proj 0) (.proj 1)) (v2 (xs 0) (xs 1))=xs 2 at hp
    rw [pairE,Equations.proj,Equations.proj] at hp
    change pairN (xs 0) (xs 1)=xs 2 at hp
    apply (projectedValueCheckIff first (fun _=>2) 0 xs).mpr
    have e:(fun _ : Fin 1=>xs 2)=Aperture.PRA.push (xs 2) Fin.elim0:=by
      funext j; exact Fin.cases rfl (fun z=>Fin.elim0 z) j
    rw [e]
    change F (xs 2)=xs 0
    rw [←hp,fstPair]
  · intro u hu
    have e:u=f:=by simpa using hu
    subst u
    exact (projectedValueCheckRead pairPR (v2 0 1) 2 ts).mpr h

theorem pairSecond (a b z:Term)(h:D T Γ (graph pairPR (v2 a b) z)):
    D T Γ (graph second (fun _=>z) b) := by
  let ts:=v3 a b z
  let f:=projectedValueCheck (n:=3) pairPR (v2 0 1) 2
  let g:=projectedValueCheck (n:=3) second (fun _=>2) 1
  apply (projectedValueCheckRead second (fun _=>2) 1 ts).mp
  apply projectedRoster [f] g ?_ ts ?_
  · intro M _ _ xs h
    have hp:=(projectedValueCheckIff pairPR (v2 0 1) 2 xs).mp (h f (by simp))
    rw [mapV2] at hp
    change eval (pair (.proj 0) (.proj 1)) (v2 (xs 0) (xs 1))=xs 2 at hp
    rw [pairE,Equations.proj,Equations.proj] at hp
    change pairN (xs 0) (xs 1)=xs 2 at hp
    apply (projectedValueCheckIff second (fun _=>2) 1 xs).mpr
    have e:(fun _ : Fin 1=>xs 2)=Aperture.PRA.push (xs 2) Fin.elim0:=by
      funext j; exact Fin.cases rfl (fun z=>Fin.elim0 z) j
    rw [e]
    change G (xs 2)=xs 1
    rw [←hp,sndPair]
  · intro u hu
    have e:u=f:=by simpa using hu
    subst u
    exact (projectedValueCheckRead pairPR (v2 0 1) 2 ts).mpr h

theorem endpointFiberRead (r:Relation 2)(inv:Relation 1)(i a z s:Term)
    (p:D T Γ (graph pairPR (v2 i a) z)):
    D T Γ ((endpointFiber r inv).compile (v2 z s)) ↔ D T Γ ((endpoint r inv).compile (v3 a i s)) := by
  apply mapPRRead
  intro j
  refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>Fin.cases (eqRefl _) (fun u=>Fin.elim0 u) l) k) j
  · exact (projectGraphRead second (fun _=>0) (v2 z s) a).mpr (pairSecond i a z p)
  · exact (projectGraphRead first (fun _=>0) (v2 z s) i).mpr (pairFirst i a z p)

theorem graphRowRead (r:Relation 2)(inv:Relation 1)(i a s:Term)(X x:Nat)
    (spec:D T Γ (relationFiberSpec (endpointFiber r inv) (fun _=>s) X x))
    (fresh:x∉s.vars):
    D T Γ ((graphRow X).compile (v2 i a)) ↔ D T Γ ((endpoint r inv).compile (v3 a i s)) := by
  let B:=L2.Form.iff (.mem (.var x) X) ((endpointFiber r inv).compile (Fin.cases (.var x) (fun _=>s)))
  constructor
  · intro d
    apply withGraphValue pairPR (v2 i a) _ (boundNums B)
    intro z hz p
    let Δ:=Γ++[graph pairPR (v2 i a) (.var z)]
    have ex:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    have mem:= (memCompileValue pairPR (v2 i a) X (.var z) p).mp (weaken d ex)
    have ft := (relationFiberAtVar (endpointFiber r inv) (fun _=>s) X x z (weaken spec ex)
      (fun _=>fresh) hz).mp mem
    have e:(Fin.cases (.var z) (fun _=>s):Fin 2→Term)=v2 (.var z) s:=by
      funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun u=>Fin.elim0 u) k) j
    rw [e] at ft
    exact (endpointFiberRead r inv i a (.var z) s p).mp ft
  · intro d
    apply withGraphValue pairPR (v2 i a) _ (boundNums B)
    intro z hz p
    let Δ:=Γ++[graph pairPR (v2 i a) (.var z)]
    have ex:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    have ft:=(endpointFiberRead r inv i a (.var z) s p).mpr (weaken d ex)
    have e:(Fin.cases (.var z) (fun _=>s):Fin 2→Term)=v2 (.var z) s:=by
      funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun u=>Fin.elim0 u) k) j
    rw [←e] at ft
    have mem:=(relationFiberAtVar (endpointFiber r inv) (fun _=>s) X x z (weaken spec ex)
      (fun _=>fresh) hz).mpr ft
    exact (memCompileValue pairPR (v2 i a) X (.var z) p).mpr mem

/-- One arithmetical comprehension instance supplies the actual coded
endpoint graph; no path oracle or class of arbitrary subsets is assumed. -/
theorem trajectoryComprehend (r:Relation 2)(inv:Relation 1)(s:Term)(X x:Nat)
    (fresh:X∉((endpointFiber r inv).compile (Fin.cases (.var x) (fun _=>s))).freeSetVars):
    D T Γ (.ex1 X (relationFiberSpec (endpointFiber r inv) (fun _=>s) X x)) :=
  relationFiberDerives _ _ _ _ fresh

#print axioms graphRowRead
#print axioms trajectoryComprehend
end L2Logic.Arithmetized.Trajectory
