import ArithmeticHenkin.DefinableSoundness
import L2Logic.PRGraphTransport
import L2Logic.ArithmeticRelations
import GradedClockArithmetic.CandidateFormula
set_option autoImplicit false
namespace L2Logic.ACA0.DefinableSets
open Aperture.Bridge Aperture.PRA
open L2Logic.L2 L2Logic.Arithmetized
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation
open L2Logic.ACA0.Context (graph)
open Aperture.Graded.ArrowFloor.Candidate (modelHolds)
variable {M : Type} [Ops M] [Model M] (A : Arithmetic M) {P Q : M→Prop}

omit [Ops M] [Model M] in
theorem termEvalUpdateFresh (t : Term) (a : NEnv M) (z : Nat) (v : M)
    (h : z∉t.vars) : termEval A (upd a z v) t=termEval A a t := by
  induction t with
  | var x =>
    have ne : x≠z := by intro e;subst x;exact h (by simp [Term.vars])
    simp [termEval,upd,ne]
  | zero=>rfl
  | succ t ih => simp [termEval,ih (by simpa [Term.vars] using h)]
  | add t u it iu =>
    have ht : z∉t.vars := fun e=>h (List.mem_append_left _ e)
    have hu : z∉u.vars := fun e=>h (List.mem_append_right _ e)
    simp only [termEval,it ht,iu hu]
  | mul t u it iu =>
    have ht : z∉t.vars := fun e=>h (List.mem_append_left _ e)
    have hu : z∉u.vars := fun e=>h (List.mem_append_right _ e)
    simp only [termEval,it ht,iu hu]

omit [Ops M] [Model M] in
theorem termEvalBoundFresh {n : Nat} (ts : Fin n→Term) (a : NEnv M) (v : M) :
    (fun i=>termEval A (upd a (bound ts .zero) v) (ts i))=fun i=>termEval A a (ts i) := by
  funext i
  apply termEvalUpdateFresh
  intro h
  have he := boundArg ts .zero i
  exact (Nat.lt_irrefl _) (he _ h)

/-- Graph interpretation is the only arithmetic-representation
hypothesis. Once supplied for the actual model every native relation
compiler, including both possible polarities and numeric binders,
has this exact semantic readback. -/
def GraphRead : Prop :=
  ∀ {k : Nat} (p : PR k) (ts : Fin k→Term) (t : Term) (a : NEnv M) (s : SEnv A P Q),
    holds A (graph p ts t) a s↔termEval A a t=eval p (fun i=>termEval A a (ts i))

omit [Model M] in
theorem nativeCompileRead (hG : GraphRead (P:=P) (Q:=Q) A)
    (hOne : termEval A (fun _=>A.zero) (.num 1)=Aperture.PRA.O)
    {k : Nat} (r : Relation k) (ts : Fin k→Term) (a : NEnv M) (s : SEnv A P Q) :
    holds A (r.compile ts) a s ↔ modelHolds (fun X=>(s X).val) r (fun i=>termEval A a (ts i)) := by
  induction r generalizing a with
  | check p =>
    change holds A (graph p ts (.num 1)) a s ↔ _
    rw [hG]
    change A.succ A.zero=eval p _↔eval p _=Aperture.PRA.O
    change A.succ A.zero=Aperture.PRA.O at hOne
    rw [hOne]
    exact eq_comm
  | mem X p =>
    let z:=bound ts .zero
    change (¬∀ v,¬holds A (.and (graph p ts (.var z)) (.mem (.var z) X)) (upd a z v) s) ↔ _
    rw [Classical.not_forall_not]
    have h (v : M) : holds A (.and (graph p ts (.var z)) (.mem (.var z) X)) (upd a z v) s ↔
        v=eval p (fun i=>termEval A a (ts i)) ∧ (s X).val v := by
      rw [holdAnd,hG]
      change (upd a z v z=eval p (fun i=>termEval A (upd a z v) (ts i)) ∧
        (s X).val (upd a z v z)) ↔ _
      rw [termEvalBoundFresh]
      simp [upd]
    rw [modelHolds]
    simp only [h,exists_eq_left]
  | imp p q ih jh =>
    change (holds A (p.compile ts) a s→holds A (q.compile ts) a s) ↔ _
    rw [ih,jh]
    rfl
  | neg p ih =>
    change (¬holds A (p.compile ts) a s) ↔ _
    rw [ih]
    rfl
  | @all k p ih =>
    let z:=bound ts .zero
    let T : Fin (k+1)→Term:=Fin.cases (.var z) ts
    change (∀ v,holds A (p.compile T) (upd a z v) s) ↔ _
    rw [modelHolds]
    apply forall_congr'
    intro v
    rw [ih]
    have e : (fun i=>termEval A (upd a z v) (T i))=Fin.cases v (fun i=>termEval A a (ts i)) := by
      funext i
      refine Fin.cases ?_ (fun j=>?_ ) i
      · simp [T,termEval,upd]
      · exact congrFun (termEvalBoundFresh A ts a v) j
    rw [e]

#print axioms nativeCompileRead
end L2Logic.ACA0.DefinableSets
