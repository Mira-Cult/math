import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RuntimeNNFRelation
import L2Logic.PRGraphCompose
import L2Logic.RelationCompValues
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code
open L2Logic.Arithmetized L2Logic.L2
open L2Logic.ACA0.Context PALogic.Spec.PA
variable {T : L2Logic.L2.Form→Prop} {Γ : List L2Logic.L2.Form}

def termAt {n : Nat} (ts : Fin n→PALogic.Spec.PA.Term) (i : Nat) : PALogic.Spec.PA.Term :=
  if h:i<n then ts ⟨i,h⟩ else .zero

def termSuccc (t : PALogic.Spec.PA.Term) : Nat→PALogic.Spec.PA.Term
  | 0=>t
  | k+1=>.succ (termSuccc t k)

def ntermAt {n : Nat} (ts : Fin n→PALogic.Spec.PA.Term) : NTerm→PALogic.Spec.PA.Term
  | .var i=>termAt ts i
  | .shifted i k=>termSuccc (termAt ts i) (k+1)
  | .num k=>.num k

theorem argGraph {n : Nat} (ts : Fin n→PALogic.Spec.PA.Term) (i : Nat) :
    L2Logic.ACA0.Context.D T Γ (graph (argPR n i) ts (termAt ts i)) := by
  unfold argPR termAt
  split <;> exact eqRefl _

theorem incGraph {n : Nat} (p : PR n) (ts : Fin n→PALogic.Spec.PA.Term) (v : PALogic.Spec.PA.Term)
    (h : L2Logic.ACA0.Context.D T Γ (graph p ts v)) : L2Logic.ACA0.Context.D T Γ (graph (inc p) ts (.succ v)) :=
  graphCompIntro .succ (fun _=>p) ts (fun _=>v) (.succ v) (fun _=>h) (eqRefl _)

theorem addConstGraph {n : Nat} (ts : Fin n→PALogic.Spec.PA.Term) (p : PR n) (v : PALogic.Spec.PA.Term)
    (h : L2Logic.ACA0.Context.D T Γ (graph p ts v)) (k : Nat) :
    L2Logic.ACA0.Context.D T Γ (graph (addConstPR p k) ts (termSuccc v k)) := by
  induction k with
  | zero=>exact h
  | succ k ih=>exact incGraph _ _ _ ih

theorem constantGraph {n : Nat} (ts : Fin n→PALogic.Spec.PA.Term) (k : Nat) :
    L2Logic.ACA0.Context.D T Γ (graph (Aperture.Code.constant k) ts (.num k)) := by
  induction k with
  | zero=>exact eqRefl _
  | succ k ih=>exact incGraph _ _ _ ih

theorem ntermGraph {n : Nat} (ts : Fin n→PALogic.Spec.PA.Term) (v : NTerm) :
    L2Logic.ACA0.Context.D T Γ (graph (ntermPR n v) ts (ntermAt ts v)) := by
  cases v with
  | var i=>exact argGraph ts i
  | num k=>exact constantGraph ts k
  | shifted i k=>exact addConstGraph ts _ _ (argGraph ts i) (k+1)

theorem arithAtomReadback {n : Nat} (ts : Fin n→PALogic.Spec.PA.Term) (p : PR 2) (op : PR 3)
    (s : Nat) (args : List NTerm) :
    L2Logic.ACA0.Context.D T Γ ((positiveRel n p op s args).compile ts) ↔
      L2Logic.ACA0.Context.D T Γ (graph (runtimePredicatePR p op s args.length) (fun i=>ntermAt ts args[i.val]) (.num 1)) :=
  graphCompValues _ _ ts _ _ (fun i=>ntermGraph ts args[i.val])

theorem rowAtomReadback {n : Nat} (ts : Fin n→PALogic.Spec.PA.Term) (i : Nat) (v : NTerm) :
    L2Logic.ACA0.Context.D T Γ ((Relation.mem i (ntermPR n v)).compile ts) ↔ L2Logic.ACA0.Context.D T Γ (.mem (ntermAt ts v) i) :=
  L2Logic.Arithmetized.Relation.memCompileValue _ _ _ _ (ntermGraph ts v)

#print axioms ntermGraph
#print axioms arithAtomReadback
#print axioms rowAtomReadback
end ParameterFreeReaders.Buchholz.ID.Candidates
