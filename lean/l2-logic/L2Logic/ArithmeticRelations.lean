import L2Logic.IndexedSemantics
import L2Logic.ArithmeticalRelations
import PALogic.PRRepresentation

/-! A literal compiler of first-order arithmetic/set-membership
relations to the existing L2 formula syntax. All numeric operations
are concrete PR descriptions, and all quantifiers here are numeric;
the named set variables are parameters, not new sorts. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized
open PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls PALogic.PATrace
open L2Logic.L2 L2Logic.Indexed
open Aperture.Bridge

inductive Relation : Nat→Type where
  | check {n : Nat} (p : PR n) : Relation n
  | mem {n : Nat} (X : Nat) (p : PR n) : Relation n
  | imp {n : Nat} (p q : Relation n) : Relation n
  | neg {n : Nat} (p : Relation n) : Relation n
  | all {n : Nat} (p : Relation (n+1)) : Relation n

namespace Relation

def and {n : Nat} (p q : Relation n) : Relation n := .neg (.imp p (.neg q))
def iff {n : Nat} (p q : Relation n) : Relation n := .and (.imp p q) (.imp q p)
def ex {n : Nat} (p : Relation (n+1)) : Relation n := .neg (.all (.neg p))

def holds {U : Type} (M : U→Nat→Prop) (s : IndexEnv U) : {n : Nat}→Relation n→(Fin n→Nat)→Prop
  | _,.check p,xs=>p.eval xs=1
  | _,.mem X p,xs=>M (s X) (p.eval xs)
  | _,.imp p q,xs=>holds M s p xs→holds M s q xs
  | _,.neg p,xs=>¬holds M s p xs
  | _,.all p,xs=>∀ a,holds M s p (cons a xs)

def compile : {n : Nat}→Relation n→(Fin n→Term)→L2.Form
  | _,.check p,ts=>ofPA (PALogic.PRRepresentation.compile p ts (.num 1))
  | _,.mem X p,ts=>
    let z:=bound ts .zero
    .ex0 z (.and (ofPA (PALogic.PRRepresentation.compile p ts (.var z))) (.mem (.var z) X))
  | _,.imp p q,ts=>.imp (compile p ts) (compile q ts)
  | _,.neg p,ts=>.neg (compile p ts)
  | _,.all p,ts=>.all0 (bound ts .zero) (compile p (Fin.cases (.var (bound ts .zero)) ts))

theorem compile_arith {n : Nat} (p : Relation n) (ts : Fin n→Term) : IsArith (compile p ts) := by
  induction p with
  | check p => exact CodedOmega.Arithmetic.ofPA_arith _
  | mem X p => unfold compile L2.Form.ex0 L2.Form.and IsArith; exact ⟨CodedOmega.Arithmetic.ofPA_arith _,trivial⟩
  | imp p q ih jh => exact ⟨ih _,jh _⟩
  | neg p ih => exact ih _
  | all p ih => exact ih _

theorem ofPA_indexed {U : Type} (M : U→Nat→Prop) (a : Env) (s : IndexEnv U) (p : PALogic.Spec.PA.Form) :
    (ofPA p).holdsIndexed M a s ↔ p.holds a := by
  induction p generalizing a with
  | eq t u => rfl
  | lt t u => rfl
  | imp p q ih jh => simp only [ofPA,Form.holdsIndexed,PALogic.Spec.PA.Form.holds,ih,jh]
  | neg p ih=>simp only [ofPA,Form.holdsIndexed,PALogic.Spec.PA.Form.holds,ih]
  | all x p ih=>simp only [ofPA,Form.holdsIndexed,PALogic.Spec.PA.Form.holds,ih]

theorem evalBoundFresh {n : Nat} (ts : Fin n→Term) (a : Env) (v : Nat) :
    (fun i=>(ts i).eval (a.update (bound ts .zero) v)) = fun i=>(ts i).eval a := by
  funext i
  apply eval_update_of_vars_lt a (ts i) (bound ts .zero) (bound ts .zero) v
    (boundArg ts .zero i)
  exact Nat.le_refl _

theorem compile_holds {U : Type} (M : U→Nat→Prop) (s : IndexEnv U)
    {n : Nat} (p : Relation n) :
    ∀ (ts : Fin n→Term) (a : Env), (compile p ts).holdsIndexed M a s ↔
      holds M s p (fun i=>(ts i).eval a) := by
  induction p with
  | check r =>
    intro ts a
    rw [compile,ofPA_indexed,compileCorrect]
    simp [holds,PALogic.PATrace.eval_num]
  | mem X r =>
    intro ts a
    let z:=bound ts .zero
    change (¬∀ v, ¬(L2.Form.and (ofPA (PALogic.PRRepresentation.compile r ts (.var z))) (.mem (.var z) X)).holdsIndexed M (a.update z v) s)↔_
    rw [Classical.not_forall_not]
    simp only [l2_and_holds,ofPA_indexed,Term.eval,Env.update,ite_true,Form.holdsIndexed,holds]
    have spec (v : Nat) : (PALogic.PRRepresentation.compile r ts (.var z)).holds (a.update z v) ↔
        r.eval (fun i=>(ts i).eval a)=v := by
      rw [compileCorrect]
      change r.eval (fun i=>(ts i).eval (a.update (bound ts .zero) v)) = _ ↔ _
      rw [evalBoundFresh ts a v]
      simp [Term.eval,Env.update,z]
    simp only [spec]
    constructor
    · rintro ⟨v,rfl,h⟩; exact h
    · intro h; exact ⟨_,rfl,h⟩
  | imp p q ih jh =>
    intro ts a
    change (((compile p ts).holdsIndexed M a s)→(compile q ts).holdsIndexed M a s)↔_
    rw [ih,jh]
    rfl
  | neg p ih =>
    intro ts a
    change (¬(compile p ts).holdsIndexed M a s)↔_
    rw [ih]
    rfl
  | @all m p ih =>
    intro ts a
    let T : Fin (m+1)→Term := Fin.cases (.var (bound ts .zero)) ts
    change (∀ v, (compile p T).holdsIndexed M (a.update (bound ts .zero) v) s)↔_
    simp only [ih,holds]
    apply forall_congr' fun v=>?_
    have eq : (fun i : Fin (m+1)=>(T i).eval (a.update (bound ts .zero) v)) =
      cons v (fun i=>(ts i).eval a) := by
      funext i
      refine Fin.cases ?_ (fun j=>?_ ) i
      · simp [T,Term.eval,Env.update,cons]
      · simp only [T,Fin.cases_succ,cons]
        exact congrFun (evalBoundFresh ts a v) j
    rw [eq]

theorem holds_and {U : Type} (M : U→Nat→Prop) (s : IndexEnv U) {n : Nat} (p q : Relation n) (xs : Fin n→Nat) :
    holds M s (.and p q) xs ↔ holds M s p xs ∧ holds M s q xs := by
  change (¬(holds M s p xs→¬holds M s q xs))↔_
  classical
  by_cases hp : holds M s p xs <;> by_cases hq : holds M s q xs <;> simp [hp,hq]

theorem holds_iff {U : Type} (M : U→Nat→Prop) (s : IndexEnv U) {n : Nat} (p q : Relation n) (xs : Fin n→Nat) :
    holds M s (.iff p q) xs ↔ (holds M s p xs ↔ holds M s q xs) := by
  rw [iff,holds_and]
  exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

theorem holds_ex {U : Type} (M : U→Nat→Prop) (s : IndexEnv U) {n : Nat} (p : Relation (n+1)) (xs : Fin n→Nat) :
    holds M s (.ex p) xs ↔ ∃ v, holds M s p (cons v xs) :=
  Classical.not_forall_not

#print axioms compile_arith
#print axioms compile_holds
end Relation
end L2Logic.Arithmetized
