import L2Logic.RelationPRComposition
import PRAL2BridgeMathlib436.Trajectory.LeastTransition
import L2Logic.PAEmbedding

set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized.Relation
open L2Logic.L2 PALogic.Spec.PA Aperture.Bridge

def setNames : {n:Nat}→Relation n→List Nat
  | _,.check _=>[]
  | _,.mem X _=>[X]
  | _,.imp p q=>setNames p++setNames q
  | _,.neg p=>setNames p
  | _,.all p=>setNames p

theorem compileSetNames {n:Nat}(r:Relation n)(ts:Fin n→Term):
    (r.compile ts).freeSetVars = r.setNames := by
  induction r with
  | check p => simp [Relation.compile,setNames,L2Logic.ofPA_freeSetVars_nil]
  | mem X p => simp [Relation.compile,setNames,L2.Form.ex0,L2.Form.and,L2.Form.freeSetVars,L2Logic.ofPA_freeSetVars_nil]
  | imp p q ih jh => simp [Relation.compile,setNames,L2.Form.freeSetVars,ih,jh]
  | neg p ih=>exact ih _
  | all p ih=>exact ih _

@[simp] theorem mapPRSetNames {n k:Nat}(r:Relation k)(gs:Fin k→PR n):
    (r.mapPRInputs gs).setNames=r.setNames := by
  induction r generalizing n with
  | check p=>rfl
  | mem X p=>rfl
  | imp p q ih jh=>simp [mapPRInputs,setNames,ih,jh]
  | neg p ih=>simp [mapPRInputs,setNames,ih]
  | all p ih=>simp [mapPRInputs,setNames,ih]

@[simp] theorem projectSetNames {n k:Nat}(r:Relation k)(idx:Fin k→Fin n):
    (r.project idx).setNames=r.setNames := by
  induction r generalizing n with
  | check p=>rfl
  | mem X p=>rfl
  | imp p q ih jh=>simp [project,setNames,ih,jh]
  | neg p ih=>simp [project,setNames,ih]
  | all p ih=>simp [project,setNames,ih]

@[simp] theorem setNamesAnd {n:Nat}(r q:Relation n):
    (Relation.and r q).setNames=r.setNames++q.setNames := rfl
@[simp] theorem setNamesEx {n:Nat}(r:Relation (n+1)):
    (Relation.ex r).setNames=r.setNames := rfl

#print axioms compileSetNames
end L2Logic.Arithmetized.Relation

namespace L2Logic.Arithmetized.Trajectory
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open Aperture.Bridge

theorem endpointSetNames {r:Relation 2}{inv:Relation 1}:
    (endpointFiber r inv).setNames = r.setNames++inv.setNames := by
  simp [endpointFiber,endpoint,endBody,endHistory,body,initial,stepHistory,steps,edgeAt,beforeBound,lastInvariant,endLookup,setNames]

theorem selectedSetNames (q:Relation 2):
    (selected q).setNames=q.setNames++q.setNames:=by
  simp [selected,leastChoice,leastPrefix,lessWitness,setNames]
end L2Logic.Arithmetized.Trajectory
