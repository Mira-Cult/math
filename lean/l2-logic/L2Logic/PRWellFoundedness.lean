import L2Logic.RelationMembership
import L2Logic.RelationScope
import L2Logic.RelationObjectRules
import L2Logic.RelationMembership
import L2Logic.PAEmbedding

/-! Literal transfinite-induction form of well-foundedness in the
original ACA0 Hilbert syntax, using its concrete PR graph compiler.
The greatest-point extension is proved entirely in that calculus. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.PRWellFoundedness
open L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls Aperture.Bridge
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation LogicCommon.Hilbert

variable {T : L2.Form→Prop} {Γ : List L2.Form}

def pairTerms (a b : Term) : Fin 2→Term := Fin.cases a (Fin.cases b Fin.elim0)
def rel (p : PR 2) (a b : Term) : L2.Form := graph p (pairTerms a b) (.num 1)



def memRel (X : Nat) : Relation 1 := .mem X (.proj 0)
def earlier (p : PR 2) (X : Nat) : Relation 1 :=
  .all (.imp (.check p) (.mem X (.proj 0)))
def progressive (p : PR 2) (X : Nat) : Relation 0 :=
  .all (.imp (earlier p X) (memRel X))
def universalMem (X : Nat) : Relation 0 := .all (memRel X)

def progF (p : PR 2) (X : Nat) : L2.Form := (progressive p X).compile Fin.elim0
def allMemF (X : Nat) : L2.Form := (universalMem X).compile Fin.elim0
def earlierF (p : PR 2) (X : Nat) (a : Term) : L2.Form :=
  (earlier p X).compile (Fin.cases a Fin.elim0)
def wfF (p : PR 2) : L2.Form := .all1 0 (.imp (progF p 0) (allMemF 0))

theorem memRelRead (X : Nat) (a : Term) :
    D T Γ ((memRel X).compile (Fin.cases a Fin.elim0)) ↔ D T Γ (.mem a X) :=
  memCompileValue (.proj 0) (Fin.cases a Fin.elim0) X a (eqRefl _)

theorem earlierElim {p : PR 2} {X : Nat} {a b : Term}
    (h : D T Γ (earlierF p X a)) (edge : D T Γ (rel p b a)) : D T Γ (.mem b X) := by
  have d := allCompileElim (.imp (.check p) (.mem X (.proj 0))) (Fin.cases a Fin.elim0) b h
  have e := mp d edge
  exact (memCompileValue (.proj 0) (pairTerms b a) X b (eqRefl _)).mp e

theorem progressElim {p : PR 2} {X : Nat} {a : Term}
    (h : D T Γ (progF p X)) (d : D T Γ (earlierF p X a)) : D T Γ (.mem a X) := by
  have e:=allCompileElim (.imp (earlier p X) (memRel X)) Fin.elim0 a h
  exact (memRelRead X a).mp (mp e d)

theorem universalMemElim {X : Nat} (h : D T Γ (allMemF X)) (a : Term) : D T Γ (.mem a X) :=
  (memRelRead X a).mp (allCompileElim (memRel X) Fin.elim0 a h)

theorem ofPASetSubst (f : PALogic.Spec.PA.Form) (X Y : Nat) :
    (ofPA f).subst1 X Y=ofPA f := by
  induction f <;> simp_all [ofPA,L2.Form.subst1]

theorem ofPASetSafe (f : PALogic.Spec.PA.Form) (X Y : Nat) : SafeSubst1 X Y (ofPA f) := by
  induction f <;> simp_all [ofPA,SafeSubst1]

def renameSet : {n : Nat}→Relation n→Nat→Nat→Relation n
  | _,.check p,_,_=>.check p
  | _,.mem Z p,X,Y=>.mem (if Z=X then Y else Z) p
  | _,.imp p q,X,Y=>.imp (renameSet p X Y) (renameSet q X Y)
  | _,.neg p,X,Y=>.neg (renameSet p X Y)
  | _,.all p,X,Y=>.all (renameSet p X Y)

theorem compileRenameSet {n : Nat} (r : Relation n) (X Y : Nat) :
    ∀ ts,(r.compile ts).subst1 X Y=(renameSet r X Y).compile ts := by
  induction r with
  | check p => intro ts; exact ofPASetSubst _ _ _
  | mem Z p => intro ts; simp [Relation.compile,renameSet,L2.Form.ex0,L2.Form.and,L2.Form.subst1,ofPASetSubst]
  | imp p q ih jh=>intro ts; simp [Relation.compile,renameSet,L2.Form.subst1,ih,jh]
  | neg p ih=>intro ts; simp [Relation.compile,renameSet,L2.Form.subst1,ih]
  | all p ih=>intro ts; simp [Relation.compile,renameSet,L2.Form.subst1,ih]

theorem compileSafeSet {n : Nat} (r : Relation n) (X Y : Nat) : ∀ ts, SafeSubst1 X Y (r.compile ts) := by
  induction r with
  | check p=>intro ts; exact ofPASetSafe _ _ _
  | mem Z p=>intro ts; simp [Relation.compile,L2.Form.ex0,L2.Form.and,SafeSubst1,ofPASetSafe]
  | imp p q ih jh=>intro ts; exact ⟨ih _,jh _⟩
  | neg p ih=>exact ih
  | all p ih=>intro ts; exact ih _

theorem wfElim (p : PR 2) (X : Nat) (h : D T Γ (wfF p)) :
    D T Γ (.imp (progF p X) (allMemF X)) := by
  have a := all1Elim h X (show SafeSubst1 0 X (.imp (progF p 0) (allMemF 0)) from
    ⟨compileSafeSet _ _ _ _,compileSafeSet _ _ _ _⟩)
  change D T Γ (.imp ((progF p 0).subst1 0 X) ((allMemF 0).subst1 0 X)) at a
  simpa only [progF,allMemF,compileRenameSet,progressive,earlier,memRel,universalMem,renameSet,ite_true] using a

theorem progressClosed (p : PR 2) (X : Nat) : (progF p X).freeNumVars=[] := closedNumerical
theorem allMemClosed (X : Nat) : (allMemF X).freeNumVars=[] := closedNumerical
theorem wfClosed (p : PR 2) : (wfF p).freeNumVars=[] := by
  simp [wfF,L2.Form.freeNumVars,progressClosed,allMemClosed]

theorem natCases (a : Term) (z : Nat) (hz : z∉a.vars) :
    D T Γ (.or (.eq a .zero) (.ex0 z (.eq a (.succ (.var z))))) := by
  let x:=freshVar (z::a.vars)
  have xz : x≠z:=fun e=>freshVar_not_mem (z::a.vars) (by simp [x,e])
  let P := L2.Form.or (.eq (.var x) .zero) (.ex0 z (.eq (.var x) (.succ (.var z))))
  have subst (t : Term) : P.subst0 x t=.or (.eq t .zero) (.ex0 z (.eq t (.succ (.var z)))) := by
    simp [P,L2.Form.or,L2.Form.ex0,L2.Form.subst0,Term.subst,Ne.symm xz]
  have base : D T [] (P.subst0 x .zero) := by
    rw [subst]
    exact (under T []).or_inl (eqRefl _)
  have step : D T [P] (P.subst0 x (.succ (.var x))) := by
    rw [subst]
    apply (under T [P]).or_inr
    apply ex0Intro (s:=.var x)
    · trivial
    · simpa [L2.Form.subst0,Term.subst,xz] using (eqRefl (T:=T) (Γ:=[P]) (.succ (.var x)))
  have i : D T [] (.all0 x P) := induction (by simp [P,L2.Form.or,L2.Form.ex0,IsArith])
    (by simp [P,L2.Form.or,L2.Form.ex0,SafeSubst0,Term.vars]) (by simp [P,L2.Form.or,L2.Form.ex0,SafeSubst0,Term.vars,Ne.symm xz]) base step (by simp)
  have d := all0Elim i a (by simp [P,L2.Form.or,L2.Form.ex0,SafeSubst0,hz])
  rw [subst] at d
  exact weaken d (by simp)

#print axioms earlierElim
#print axioms progressElim
#print axioms wfElim
#print axioms natCases

open L2Logic.Indexed

def standardMember (S : Nat→Prop) (x : Nat) := S x

theorem wfFStandardExact (p : PR 2) (a : Env) (s : IndexEnv (Nat→Prop)) :
    (wfF p).holdsIndexed standardMember a s ↔ WellFounded (fun y x=> test p y x=1) := by
  change (∀ P : Nat→Prop, (progF p 0).holdsIndexed standardMember a (IndexEnv.update s 0 P) →
    (allMemF 0).holdsIndexed standardMember a (IndexEnv.update s 0 P)) ↔ _
  simp only [progF,allMemF,compile_holds,progressive,earlier,memRel,universalMem,
    Relation.holds,standardMember,IndexEnv.update,ite_true,PR.eval,cons]
  simp only [Fin.cases_zero]
  have empty : (fun i : Fin 0=>Term.eval a (Fin.elim0 i))=Fin.elim0 := funext fun i=>Fin.elim0 i
  rw [empty]
  change (∀ P : Nat→Prop, (∀ x,(∀ y,test p y x=1→P y)→P x)→∀ x,P x) ↔ _
  constructor
  · intro h
    exact ⟨fun x=>h (Acc (fun y x=>test p y x=1)) (fun y ih=>Acc.intro y ih) x⟩
  · intro h P H x
    exact h.induction x (fun y ih=>H y ih)

#print axioms wfFStandardExact
end L2Logic.ACA0.PRWellFoundedness
