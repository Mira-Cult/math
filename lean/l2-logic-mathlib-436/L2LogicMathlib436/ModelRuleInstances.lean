import L2LogicMathlib436.ModelSentence
import L2Logic.RelationObjectRules
import L2LogicMathlib436.ModelOpening

/-! Literal arbitrary-term instances of the actual coded-model
compositional clauses. No metamathematical satisfaction oracle. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
open L2Logic.ACA0.Context LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem closeAllApply {n : Nat} (r : Relation n) (ts : Fin n→Term)
    (d : D T Γ ((closeAll r).compile Fin.elim0)) : D T Γ (r.compile ts) := by
  induction n with
  | zero =>
    have e : ts=Fin.elim0:=funext (fun i=>Fin.elim0 i)
    subst ts
    exact d
  | succ n ih =>
    have all : D T Γ ((Relation.all r).compile (fun i=>ts i.succ)) :=
      ih (.all r) (fun i=>ts i.succ) d
    have res:=Relation.allCompileElim r (fun i=>ts i.succ) (ts 0) all
    have eq : Fin.cases (ts 0) (fun i=>ts i.succ)=ts:=by
      funext i
      exact Fin.cases rfl (fun _=>rfl) i
    rw [eq] at res
    exact res

def rawEqRel (S : Nat) : Relation 4 :=
  let a : PR 4 := .proj 0
  let b : PR 4 := .proj 1
  let t : PR 4 := .proj 2
  let u : PR 4 := .proj 3
  .imp (.and (termValid t) (termValid u))
    (.iff (satCode S (code2 0 t u) a b) (relEq (termEvalPR a t) (termEvalPR a u)))

def rawLtRel (S : Nat) : Relation 4 :=
  let a : PR 4 := .proj 0
  let b : PR 4 := .proj 1
  let t : PR 4 := .proj 2
  let u : PR 4 := .proj 3
  .imp (.and (termValid t) (termValid u))
    (.iff (satCode S (code2 1 t u) a b) (relLt (termEvalPR a t) (termEvalPR a u)))

def rawMemRel (R S : Nat) : Relation 4 :=
  let a : PR 4 := .proj 0
  let b : PR 4 := .proj 1
  let t : PR 4 := .proj 2
  let X : PR 4 := .proj 3
  .imp (termValid t)
    (.iff (satCode S (code2 2 t X) a b) (rowCode R (lookupPR b X) (termEvalPR a t)))

def rawImpRel (S : Nat) : Relation 4 :=
  let a : PR 4 := .proj 0
  let b : PR 4 := .proj 1
  let p : PR 4 := .proj 2
  let q : PR 4 := .proj 3
  .imp (.and (formValid p) (formValid q))
    (.iff (satCode S (code2 3 p q) a b) (.imp (satCode S p a b) (satCode S q a b)))

def rawNegRel (S : Nat) : Relation 3 :=
  let a : PR 3 := .proj 0
  let b : PR 3 := .proj 1
  let p : PR 3 := .proj 2
  .imp (formValid p)
    (.iff (satCode S (code1 4 p) a b) (.neg (satCode S p a b)))

def rawAll0Rel (S : Nat) : Relation 4 :=
  let a : PR 4 := .proj 0
  let b : PR 4 := .proj 1
  let x : PR 4 := .proj 2
  let p : PR 4 := .proj 3
  .imp (formValid p)
    (.iff (satCode S (code2 5 x p) a b) (.all
      (satCode S (.proj 4) (push (.proj 3) (.proj 0) (.proj 1)) (.proj 2))))

def rawAll1Rel (S : Nat) : Relation 4 :=
  let a : PR 4 := .proj 0
  let b : PR 4 := .proj 1
  let X : PR 4 := .proj 2
  let p : PR 4 := .proj 3
  .imp (formValid p)
    (.iff (satCode S (code2 6 X p) a b) (.all
      (satCode S (.proj 4) (.proj 1) (push (.proj 3) (.proj 0) (.proj 2)))))

structure InstanceRules (T : L2.Form→Prop) (Γ : List L2.Form) (R S : Nat) : Prop where
  eq : ∀ ts,D T Γ ((rawEqRel S).compile ts)
  lt : ∀ ts,D T Γ ((rawLtRel S).compile ts)
  mem : ∀ ts,D T Γ ((rawMemRel R S).compile ts)
  imp : ∀ ts,D T Γ ((rawImpRel S).compile ts)
  neg : ∀ ts,D T Γ ((rawNegRel S).compile ts)
  all0 : ∀ ts,D T Γ ((rawAll0Rel S).compile ts)
  all1 : ∀ ts,D T Γ ((rawAll1Rel S).compile ts)

theorem instanceRules {R S : Nat} (h : ModelClauses T Γ R S) : InstanceRules T Γ R S where
  eq ts := closeAllApply (rawEqRel S) ts h.eq
  lt ts := closeAllApply (rawLtRel S) ts h.lt
  mem ts := closeAllApply (rawMemRel R S) ts h.mem
  imp ts := closeAllApply (rawImpRel S) ts h.imp
  neg ts := closeAllApply (rawNegRel S) ts h.neg
  all0 ts := closeAllApply (rawAll0Rel S) ts h.all0
  all1 ts := closeAllApply (rawAll1Rel S) ts h.all1

#print axioms closeAllApply
#print axioms instanceRules
end L2Logic.Arithmetized
