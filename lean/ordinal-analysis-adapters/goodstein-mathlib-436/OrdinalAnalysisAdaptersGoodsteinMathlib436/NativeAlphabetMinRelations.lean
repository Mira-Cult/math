import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetClassCode
import L2Logic.RelationExistential
import L2Logic.RelationFreshQuantifier

/-! Literal relation-language representation of the bad-prefix
argument. The object-level quantifier operations use the existing
capture-safe compiler instead of hand-chosen bound names. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding
open OrdinalProperties.Goodstein.Model
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def args4 {A:Type}(a b c d:A):Fin 4→A:=Fin.cases a (Fin.cases b (v2 c d))
def args5 {A:Type}(a b c d e:A):Fin 5→A:=Fin.cases a (args4 b c d e)
def args6 {A:Type}(a b c d e f:A):Fin 6→A:=Fin.cases a (args5 b c d e f)

def classRel (X:Nat):Relation 5:=.and (.mem X (.proj 0)) (.check classProgram)
def classBelowIndex:Fin 5→Fin 6:=args5 0 2 3 4 5
def belowRel (X:Nat):Relation 6:=
  .and (.and (.mem X (.proj 0)) (.check (projectPR classProgram classBelowIndex)))
    (.check (projectPR rawLess (v2 (0:Fin 6) 1)))

def badRel (X:Nat):Relation 4:=.and (.ex (classRel X))
  (.all (.imp (classRel X) (.ex (belowRel X))))
def badBoundRel (X:Nat):Relation 2:=
  .and (.check (projectPR domainCode (v2 (1:Fin 2) 0))) (.ex (.ex (badRel X)))

def classFormula (X:Nat)(a p k e j:Term):L2Logic.L2.Form:=
  (classRel X).compile (args5 a p k e j)
def badFormula (X:Nat)(p k e j:Term):L2Logic.L2.Form:=
  (badRel X).compile (args4 p k e j)
def belowFormula (X:Nat)(b a p k e j:Term):L2Logic.L2.Form:=
  (belowRel X).compile (args6 b a p k e j)

theorem classRead (X:Nat)(a p k e j:Term):
    D T Γ (classFormula X a p k e j) ↔
      (D T Γ (.mem a X) ∧ D T Γ (graph classProgram (args5 a p k e j) (.num 1))):=by
  let ts:=args5 a p k e j
  let P:=(Relation.mem X (.proj 0)).compile ts
  let Q:=(Relation.check classProgram).compile ts
  change D T Γ (.and P Q)↔_
  let H:=under T Γ
  have read:=projectMemRead (T:=T) (Γ:=Γ) X (0:Fin 5) ts
  constructor
  · intro h
    exact ⟨read.mp (mp (H.and_left _ _) h),mp (H.and_right _ _) h⟩
  · rintro ⟨a,b⟩
    exact H.and_intro (read.mpr a) b

theorem belowRead (X:Nat)(b a p k e j:Term):
    D T Γ (belowFormula X b a p k e j)↔
      (D T Γ (classFormula X b p k e j)∧D T Γ (graph rawLess (v2 b a) (.num 1))):=by
  let ts:=args6 b a p k e j
  let P:=(Relation.mem X (.proj 0)).compile ts
  let Q:=(Relation.check (projectPR classProgram classBelowIndex)).compile ts
  let R:=(Relation.check (projectPR rawLess (v2 (0:Fin 6) 1))).compile ts
  change D T Γ (.and (.and P Q) R)↔_
  let H:=under T Γ
  have pp:=projectMemRead (T:=T) (Γ:=Γ) X (0:Fin 6) ts
  have qq:=projectCheckRead (T:=T) (Γ:=Γ) classProgram classBelowIndex ts
  have rr:=projectCheckRead (T:=T) (Γ:=Γ) rawLess (v2 (0:Fin 6) 1) ts
  have cq:(fun i=>ts (classBelowIndex i))=args5 b p k e j:=by
    funext i
    exact Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.cases rfl (fun m=>Fin.cases rfl (fun n=>Fin.cases rfl (fun z=>Fin.elim0 z) n) m) l) k) i
  have rq:(fun i=>ts (v2 (0:Fin 6) 1 i))=v2 b a:=by
    funext i;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) i
  rw [cq] at qq;rw [rq] at rr
  constructor
  · intro d
    have h:=mp (H.and_left _ _) d
    exact ⟨(classRead X b p k e j).mpr ⟨pp.mp (mp (H.and_left _ _) h),qq.mp (mp (H.and_right _ _) h)⟩,
      rr.mp (mp (H.and_right _ _) d)⟩
  · rintro ⟨c,l⟩
    have h:=(classRead X b p k e j).mp c
    exact H.and_intro (H.and_intro (pp.mpr h.1) (qq.mpr h.2)) (rr.mpr l)

theorem badNonempty (X:Nat)(p k e j:Term)(bad:D T Γ (badFormula X p k e j)):
    D T Γ ((Relation.ex (classRel X)).compile (args4 p k e j)):=
  mp ((under T Γ).and_left _ _) bad

theorem badDescend (X:Nat)(a p k e j:Term)(bad:D T Γ (badFormula X p k e j))
    (mem:D T Γ (classFormula X a p k e j)):
    D T Γ ((Relation.ex (belowRel X)).compile (args5 a p k e j)):=by
  have all:D T Γ ((Relation.all (.imp (classRel X) (.ex (belowRel X)))).compile (args4 p k e j)):=
    mp ((under T Γ).and_right _ _) bad
  exact mp (allCompileElim _ _ a all) mem

theorem badIntro (X:Nat)(p k e j:Term)
    (ne:D T Γ ((Relation.ex (classRel X)).compile (args4 p k e j)))
    (step:∀ a:Term,D T (Γ++[classFormula X a p k e j]) ((Relation.ex (belowRel X)).compile (args5 a p k e j))):
    D T Γ (badFormula X p k e j):=by
  apply (under T Γ).and_intro ne
  apply allCompileIntroFresh _ _ []
  intro x _ _ _
  apply introImp
  exact step (.var x)

#print axioms classRead
#print axioms belowRead
#print axioms badDescend
#print axioms badIntro
end OrdinalProperties.Goodstein.Coded
