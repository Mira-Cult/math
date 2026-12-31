import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetBadMinimum
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinL2Transfer
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetMinimumSuccessor
import L2Logic.PRGraphSuccessor

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open OrdinalProperties.Goodstein.Model
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def lowerGrade:PR 1:=one pred pred
def gradeMarker:PR 2:=two markerProgram (one lowerGrade (.proj 0)) (.proj 1)
def markerRangeRel:Relation 2:=.ex (.check (projectPR (graphValueCheck gradeMarker) (args3 (1:Fin 3) 2 0)))

theorem graphPredSucc (a:Term):D T Γ (graph pred (fun _=>.succ a) a):=by
  apply withGraphValue pred (fun _=>a) _ []
  intro u _ h
  apply graphRecSuccIntro .zero (.proj 1) Fin.elim0 a (.var u) a
  · exact h
  · exact eqRefl _

theorem graphLowerGrade (a:Term):D T Γ (graph lowerGrade (fun _=>.succ (.succ a)) a):=by
  unfold lowerGrade one
  exact graphCompIntro pred (fun _=>pred) (fun _=>.succ (.succ a)) (fun _=>.succ a) a
    (fun _=>graphPredSucc (.succ a)) (graphPredSucc a)

theorem gradeMarkerRead (n i a:Term):
    D T Γ (graph gradeMarker (v2 (.succ (.succ n)) i) a)↔
    D T Γ (graph markerProgram (v2 n i) a):=by
  let f:=one lowerGrade (.proj 0 : PR 2)
  let g:PR 2:=.proj 1
  have fg:D T Γ (graph f (v2 (.succ (.succ n)) i) n):=
    graphCompIntro lowerGrade (fun _=>.proj 0) (v2 (.succ (.succ n)) i) (fun _=>.succ (.succ n)) n
      (fun _=>eqRefl _) (graphLowerGrade n)
  have gg:D T Γ (graph g (v2 (.succ (.succ n)) i) i):=eqRefl _
  change D T Γ (graph (.comp markerProgram (Fin.cases f (Fin.cases g Fin.elim0))) (v2 (.succ (.succ n)) i) a)↔_
  exact graphCompValues markerProgram _ _ _ _ (fun c=>Fin.cases fg (fun k=>Fin.cases gg (fun z=>Fin.elim0 z) k) c)

theorem rangeWitnessRead (n a i:Term):
    D T Γ ((Relation.check (projectPR (graphValueCheck gradeMarker) (args3 (1:Fin 3) 2 0))).compile
      (args3 i a (.succ (.succ n))))↔D T Γ (graph markerProgram (v2 n i) a):=by
  let ts:=args3 i a (.succ (.succ n))
  have d:=projectCheckRead (T:=T) (Γ:=Γ) (graphValueCheck gradeMarker) (args3 (1:Fin 3) 2 0) ts
  have eq:(fun k=>ts (args3 (1:Fin 3) 2 0 k))=Fin.cases a (v2 (.succ (.succ n)) i):=by
    funext k;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun l=>Fin.cases rfl (fun z=>Fin.elim0 z) l) j) k
  rw [eq] at d
  exact d.trans ((graphValueCheckRead gradeMarker (v2 (.succ (.succ n)) i) a).symm.trans (gradeMarkerRead n i a))

theorem markerRangeIntro (n i a:Term)(d:D T Γ (graph markerProgram (v2 n i) a)):
    D T Γ (markerRangeRel.compile (v2 a (.succ (.succ n)))):=by
  apply existsCompileIntro (Relation.check (projectPR (graphValueCheck gradeMarker) (args3 (1:Fin 3) 2 0)))
    (v2 a (.succ (.succ n))) i
  exact (rangeWitnessRead n a i).mpr d

theorem withMarkerRangeWitness (n a:Term)(goal:L2Logic.L2.Form)(avoid:List Nat)
    (d:D T Γ (markerRangeRel.compile (v2 a (.succ (.succ n)))))
    (branch:∀ Δ i,i∉avoid→(∀ f∈Γ,f∈Δ)→D T Δ (graph markerProgram (v2 n (.var i)) a)→D T Δ goal):
    D T Γ goal:=by
  let r:=Relation.check (projectPR (graphValueCheck gradeMarker) (args3 (1:Fin 3) 2 0))
  apply existsCompileElimFresh r (v2 a (.succ (.succ n))) goal d avoid
  intro i hi _ _ _
  let Δ:=Γ++[r.compile (args3 (.var i) a (.succ (.succ n)))]
  have w:D T Δ (r.compile (args3 (.var i) a (.succ (.succ n)))):=hyp (by simp [Δ])
  exact branch Δ i hi (fun f h=>List.mem_append_left _ h) ((rangeWitnessRead n a (.var i)).mp w)

#print axioms gradeMarkerRead
#print axioms markerRangeIntro
#print axioms withMarkerRangeWitness
end OrdinalProperties.Goodstein.Coded
