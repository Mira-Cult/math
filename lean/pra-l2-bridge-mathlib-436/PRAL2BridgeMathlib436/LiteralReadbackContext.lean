import PRAL2BridgeMathlib436.LiteralArithmeticReadback
import PRAL2BridgeMathlib436.LiteralComparisonReadback
import L2Logic.RelationFreshQuantifier

/-! Fresh-name and assignment-update infrastructure for literal
arithmetic absoluteness. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}
attribute [local instance] Classical.propDecidable

def EnvBelow (ρ : Nat→Term) (n : Nat) := ∀ i v,v∈(ρ i).vars→v<n
def TermsBelow {m : Nat} (ts : Fin m→Term) (n : Nat) := ∀ i v,v∈(ts i).vars→v<n
def ContextBelow (Γ : List L2.Form) (n : Nat) := ∀ p∈Γ,∀ v∈p.freeNumVars,v<n

theorem updateEnvBelow (ρ : Nat→Term) (n x : Nat) (h:EnvBelow ρ n) :
    EnvBelow (updateEnv ρ x (.var n)) (n+1) := by
  intro i v hv
  by_cases e:i=x
  · simp [updateEnv,e,PALogic.Spec.PA.Term.vars] at hv
    omega
  · rw [updateEnv,ite_eq_right e] at hv
    exact Nat.lt_succ_of_lt (h i v hv)

theorem renameTermBelow (ρ : Nat→Term) (n : Nat) (h:EnvBelow ρ n) (t : Term) :
    ∀ v∈(renameTerm ρ t).vars,v<n := by
  induction t with
  | var x=>exact h x
  | zero=>intro v hv;cases hv
  | succ t ih=>exact ih
  | add t u ih jh | mul t u ih jh=>
    intro v hv
    rcases List.mem_append.mp hv with hv|hv
    · exact ih v hv
    · exact jh v hv

theorem alphaEnvBelow (p : L2.Form) (ρ : Nat→Term) (n : Nat) (h:EnvBelow ρ n) :
    ∀ v∈(alphaEnv ρ p n).freeNumVars,v<n := by
  induction p generalizing ρ n with
  | eq t u | lt t u=>
    intro v hv
    rcases List.mem_append.mp hv with hv|hv
    · exact renameTermBelow ρ n h t v hv
    · exact renameTermBelow ρ n h u v hv
  | mem t X=>exact renameTermBelow ρ n h t
  | imp p q ip iq=>
    intro v hv
    rcases List.mem_append.mp hv with hv|hv
    · exact ip ρ n h v hv
    · exact iq ρ n h v hv
  | neg p ih | all1 _ p ih=>exact ih ρ n h
  | all0 x p ih=>
    intro v hv
    obtain ⟨hv,ne⟩:=List.mem_filter.mp hv
    have below:=ih (updateEnv ρ x (.var n)) (n+1) (updateEnvBelow ρ n x h) v hv
    have e:v≠n:=by simpa using ne
    omega

theorem relationBelow {m : Nat} (r : Relation m) (ts : Fin m→Term) (n : Nat) (h:TermsBelow ts n) :
    ∀ v∈(r.compile ts).freeNumVars,v<n := by
  intro v hv
  obtain ⟨i,hi⟩:=Relation.compile_numScope r ts v hv
  exact h i v hi

theorem extendBelow {Γ : List L2.Form} {n : Nat} (p : L2.Form) (h:ContextBelow Γ n)
    (hp:∀ v∈p.freeNumVars,v<n) : ContextBelow (Γ++[p]) n := by
  intro q hq v hv
  rcases List.mem_append.mp hq with hq|hq
  · exact h q hq v hv
  · have e:q=p:=List.mem_singleton.mp hq
    exact hp v (e ▸ hv)

theorem consTermsBelow {m : Nat} (ts : Fin m→Term) (n : Nat) (h:TermsBelow ts n) :
    TermsBelow (Fin.cases (.var n) ts) (n+1) := by
  let us : Fin (m+1)→Term:=Fin.cases (.var n) ts
  change TermsBelow us (n+1)
  intro i v
  refine Fin.cases (motive:=fun i=>v∈(us i).vars→v<n+1) ?_ (fun j hv=>Nat.lt_succ_of_lt (h j v hv)) i
  intro hv
  have e:v=n:=by simpa [us,PALogic.Spec.PA.Term.vars] using hv
  omega

theorem updatedLookupGraph {m : Nat} (a : PR m) (ts : Fin m→Term) (ρ : Nat→Term) (x n : Nat)
    (h:∀ i,D T Γ (graph (lookupPR a (constant i)) ts (ρ i))) :
    ∀ i,D T Γ (graph (lookupPR (quantA 5 a (constant x)) (constant i)) (Fin.cases (.var n) ts) (updateEnv ρ x (.var n) i)) := by
  intro i
  by_cases eq:i=x
  · apply (graphFromModelEquality (lookupPR (quantA 5 a (constant x)) (constant i)) (.proj 0) ?_ (Fin.cases (.var n) ts) (updateEnv ρ x (.var n) i)).mpr
    · rw [updateEnv,ite_eq_left eq]
      exact eqRefl _
    · intro M _ _ ys
      simp only [lookupPR,twoE,constE,quantA,ite_true,L2Logic.Arithmetized.push,incE,pairE,evalShifted,Equations.proj]
      change lookupM (updateWord (lit x) (ys 0) (eval a (fun i=>ys i.succ))) (lit i)=ys 0
      rw [lookupUpdate,ite_eq_left (congrArg lit eq.symm)]
  · apply (graphFromModelEquality (lookupPR (quantA 5 a (constant x)) (constant i)) (shifted (lookupPR a (constant i))) ?_ (Fin.cases (.var n) ts) (updateEnv ρ x (.var n) i)).mpr
    · rw [updateEnv,ite_eq_right eq]
      exact (shiftedGraph _ ts (.var n) (ρ i)).mpr (h i)
    · intro M _ _ ys
      simp only [lookupPR,twoE,constE,quantA,ite_true,L2Logic.Arithmetized.push,incE,pairE,evalShifted,Equations.proj]
      change lookupM (updateWord (lit x) (ys 0) (eval a (fun i=>ys i.succ))) (lit i)=lookupM (eval a (fun i=>ys i.succ)) (lit i)
      rw [lookupUpdate,ite_eq_right (fun h=>eq (litInjective _ _ h.symm))]

#print axioms alphaEnvBelow
#print axioms updatedLookupGraph
end L2Logic.CodedOmega.Literal.L2Transfer
