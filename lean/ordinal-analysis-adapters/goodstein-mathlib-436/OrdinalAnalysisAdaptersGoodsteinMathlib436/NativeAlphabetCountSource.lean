import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetBadBoundSource
import L2Logic.RelationProject

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding
open OrdinalProperties.Goodstein.Model
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def countClassRel (X:Nat):Relation 6:=
  .and ((classRel X).project (args5 0 2 3 4 5))
    (.and (.check (projectPR liveProgram (v2 3 0)))
      (.and (.check (projectPR (graphValueCheck slotProgram) (args3 4 3 0)))
        (.check (projectPR (graphValueCheck countProgram) (args4 1 3 0 4)))))
def countCandidateRel (X:Nat):Relation 5:=.ex (countClassRel X)

def countClassFormula (X:Nat)(a m p k e j:Term):L2Logic.L2.Form:=
  (countClassRel X).compile (args6 a m p k e j)

theorem countClassRead (X:Nat)(a m p k e j:Term):
    D T Γ (countClassFormula X a m p k e j)↔
      D T Γ (classFormula X a p k e j) ∧
      D T Γ (graph liveProgram (v2 k a) (.num 1)) ∧
      D T Γ (graph slotProgram (v2 k a) e) ∧
      D T Γ (graph countProgram (args3 k a e) m):=by
  let ts:=args6 a m p k e j
  let A:=((classRel X).project (args5 0 2 3 4 5)).compile ts
  let B:=(Relation.check (projectPR liveProgram (v2 (3:Fin 6) 0))).compile ts
  let C:=(Relation.check (projectPR (graphValueCheck slotProgram) (args3 (4:Fin 6) 3 0))).compile ts
  let E:=(Relation.check (projectPR (graphValueCheck countProgram) (args4 (1:Fin 6) 3 0 4))).compile ts
  change D T Γ (.and A (.and B (.and C E)))↔_
  let H:=under T Γ
  have aa:=projectRead (T:=T) (Γ:=Γ) (classRel X) (args5 (0:Fin 6) 2 3 4 5) ts
  have bb:=projectCheckRead (T:=T) (Γ:=Γ) liveProgram (v2 (3:Fin 6) 0) ts
  have cc:=projectCheckRead (T:=T) (Γ:=Γ) (graphValueCheck slotProgram) (args3 (4:Fin 6) 3 0) ts
  have ee:=projectCheckRead (T:=T) (Γ:=Γ) (graphValueCheck countProgram) (args4 (1:Fin 6) 3 0 4) ts
  have aeq:(fun i=>ts (args5 (0:Fin 6) 2 3 4 5 i))=args5 a p k e j:=by
    funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.cases rfl (fun m=>Fin.cases rfl (fun z=>Fin.elim0 z) m) l) k) j) i
  have beq:(fun i=>ts (v2 (3:Fin 6) 0 i))=v2 k a:=by
    funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
  have ceq:(fun i=>ts (args3 (4:Fin 6) 3 0 i))=Fin.cases e (v2 k a):=by
    funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j) i
  have eeq:(fun i=>ts (args4 (1:Fin 6) 3 0 4 i))=Fin.cases m (args3 k a e):=by
    funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.cases rfl (fun z=>Fin.elim0 z) l) k) j) i
  rw [aeq] at aa;rw [beq] at bb;rw [ceq] at cc;rw [eeq] at ee
  have c:=cc.trans (graphValueCheckRead slotProgram (v2 k a) e).symm
  have e':=ee.trans (graphValueCheckRead countProgram (args3 k a e) m).symm
  constructor
  · intro d
    have bc:=mp (H.and_right _ _) d
    have ce:=mp (H.and_right _ _) bc
    exact ⟨aa.mp (mp (H.and_left _ _) d),bb.mp (mp (H.and_left _ _) bc),
      c.mp (mp (H.and_left _ _) ce),e'.mp (mp (H.and_right _ _) ce)⟩
  · rintro ⟨a,b,c',e⟩
    exact H.and_intro (aa.mpr a) (H.and_intro (bb.mpr b) (H.and_intro (c.mpr c') (e'.mpr e)))

theorem countCandidateIntro (X:Nat)(a m p k e j:Term)
    (mem:D T Γ (classFormula X a p k e j))
    (live:D T Γ (graph liveProgram (v2 k a) (.num 1)))
    (head:D T Γ (graph slotProgram (v2 k a) e))
    (count:D T Γ (graph countProgram (args3 k a e) m)):
    D T Γ ((countCandidateRel X).compile (args5 m p k e j)):=by
  apply existsCompileIntro (countClassRel X) (args5 m p k e j) a
  exact (countClassRead X a m p k e j).mpr ⟨mem,live,head,count⟩

#print axioms countClassRead
#print axioms countCandidateIntro
end OrdinalProperties.Goodstein.Coded
