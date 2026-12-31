import ParameterFreeReadersCoding.RuntimeAtomCombined
import L2Logic.ArithmeticRelations
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.KB
open L2Logic.Arithmetized

def paddedEnv {n : Nat} (xs : Fin n→Nat) (i : Nat) : Nat :=
  if h:i<n then xs ⟨i,h⟩ else 0

def addConstPR {n : Nat} (p : PR n) : Nat→PR n
  | 0=>p
  | k+1=>inc (addConstPR p k)
theorem addConstExact {n : Nat} (p : PR n) (k : Nat) (xs : Fin n→Nat) :
    (addConstPR p k).eval xs=p.eval xs+k := by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [addConstPR,runInc,ih]; omega

def ntermPR (n : Nat) : NTerm→PR n
  | .var j=>argPR n j
  | .shifted j k=>addConstPR (argPR n j) (k+1)
  | .num k=>Aperture.Code.constant k

theorem argPaddedExact {n : Nat} (xs : Fin n→Nat) (i : Nat) :
    (argPR n i).eval xs=paddedEnv xs i := by
  unfold argPR paddedEnv
  split <;> rfl

theorem ntermPRExact {n : Nat} (t : NTerm) (xs : Fin n→Nat) :
    (ntermPR n t).eval xs=t.eval (paddedEnv xs) := by
  cases t with
  | var j=>exact argPaddedExact _ _
  | num k=>exact runConstant k xs
  | shifted j k=>rw [ntermPR,addConstExact,argPaddedExact]; rfl

def positiveRel (n : Nat) (p : PR 2) (op : PR 3) (s : Nat) (args : List NTerm) :
    Relation n :=
  .check (.comp (runtimePredicatePR p op s args.length) (fun j=>ntermPR n args[j.val]))

theorem runtimePredicatePRAtLen (p : PR 2) (op : PR 3) (s n : Nat) (xs : List Nat) (h : xs.length=n) :
    (runtimePredicatePR p op s n).eval (fun j=>xs[j.val]?.getD 0)=1 ↔
      runtimeTruth p op s xs=true := by
  subst n
  exact runtimePredicatePRExact p op s xs

theorem positiveRelExact {U : Type} (M : U→Nat→Prop) (X : Nat→U)
    (n : Nat) (p : PR 2) (op : PR 3) (s : Nat) (args : List NTerm) (xs : Fin n→Nat) :
    (positiveRel n p op s args).holds M X xs ↔
      runtimeTruth p op s (args.map (NTerm.eval (paddedEnv xs)))=true := by
  unfold positiveRel Relation.holds
  rw [PR.eval]
  have h := runtimePredicatePRAtLen p op s args.length (args.map (NTerm.eval (paddedEnv xs))) (by simp)
  -- Dependent arity equality is exact; the mapped argument list
  -- has the same length as the literal source arguments.
  have he : (fun j : Fin args.length=> (ntermPR n args[j.val]).eval xs) =
      fun j=> ((args.map (NTerm.eval (paddedEnv xs)))[j.val]?).getD 0 := by
    funext j
    rw [ntermPRExact,List.getElem?_map,List.getElem?_eq_getElem j.isLt]
    rfl
  rw [he]
  exact h

def signRel {n : Nat} (b : Bool) (R : Relation n) : Relation n := if b then R else .neg R

def nnfRelation (p : PR 2) (op : PR 3) : (f : Formula)→(n : Nat)→Relation n
  | .arith s args b,n=>signRel b (positiveRel n p op s args)
  | .row i t b,n=>signRel b (.mem i (ntermPR n t))
  | .conj a b,n=>(nnfRelation p op a n).and (nnfRelation p op b n)
  | .disj a b,n=>.imp (.neg (nnfRelation p op a n)) (nnfRelation p op b n)
  | .all a,n=>.all (nnfRelation p op a (n+1))
  | .ex a,n=>.ex (nnfRelation p op a (n+1))

def nnfHolds (truth : Nat→List Nat→Bool) (rows : Nat→Nat→Prop) :
    Formula→(Nat→Nat)→Prop
  | .arith s args b,e=>truth s (args.map (NTerm.eval e))=b
  | .row i t b,e=>if b then rows i (t.eval e) else ¬rows i (t.eval e)
  | .conj a b,e=>nnfHolds truth rows a e ∧ nnfHolds truth rows b e
  | .disj a b,e=>nnfHolds truth rows a e ∨ nnfHolds truth rows b e
  | .all a,e=>∀ v,nnfHolds truth rows a (fun i=>match i with | 0=>v | j+1=>e j)
  | .ex a,e=>∃ v,nnfHolds truth rows a (fun i=>match i with | 0=>v | j+1=>e j)

theorem paddedCons {n : Nat} (xs : Fin n→Nat) (v : Nat) :
    paddedEnv (cons v xs)=(fun i=>match i with | 0=>v | j+1=>paddedEnv xs j) := by
  funext i
  cases i with
  | zero=>rfl
  | succ i=>
    unfold paddedEnv
    split
    next h=>change _ = (if h:i<n then xs ⟨i,h⟩ else 0)
            rw [dite_eq_left (by omega : i<n)]; rfl
    next h=>change _ = (if h:i<n then xs ⟨i,h⟩ else 0)
            rw [dite_eq_right (by omega : ¬i<n)]

theorem nnfRelationExact (p : PR 2) (op : PR 3) {U : Type}
    (M : U→Nat→Prop) (X : Nat→U) (f : Formula) (n : Nat) (xs : Fin n→Nat) :
    (nnfRelation p op f n).holds M X xs ↔
      nnfHolds (runtimeTruth p op) (fun i=>M (X i)) f (paddedEnv xs) := by
  induction f generalizing n with
  | arith s args b=>
    cases b
    · simp only [nnfRelation,signRel,Bool.false_eq_true,ite_false,Relation.holds,nnfHolds]
      rw [positiveRelExact]
      cases runtimeTruth p op s (args.map (NTerm.eval (paddedEnv xs))) <;> simp
    · simp only [nnfRelation,signRel,ite_true,nnfHolds]
      exact positiveRelExact _ _ _ _ _ _ _ _
  | row i t b=>cases b <;> simp [nnfRelation,signRel,Relation.holds,nnfHolds,ntermPRExact]
  | conj f g ih jh=>rw [nnfRelation,Relation.holds_and,ih,jh,nnfHolds]
  | disj f g ih jh=>
    simp only [nnfRelation,Relation.holds,ih,jh,nnfHolds]
    classical
    by_cases h:nnfHolds (runtimeTruth p op) (fun i=>M (X i)) f (paddedEnv xs) <;> simp [h]
  | all f ih=>simp only [nnfRelation,Relation.holds,nnfHolds,ih,paddedCons]
  | ex f ih=>simp only [nnfRelation,Relation.holds_ex,nnfHolds,ih,paddedCons]

#print axioms nnfRelationExact
end ParameterFreeReaders.Buchholz.ID.Candidates
