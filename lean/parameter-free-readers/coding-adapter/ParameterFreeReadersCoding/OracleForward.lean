import ParameterFreeReadersCoding.OracleRootCorrect
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open PRSource (GraphParity graphAtom)
open Candidates.ND (Derives)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Only the distinguished arithmetic witness oracle may occur at or
above the row being defined. Every other row is an already installed
parameter. -/
def oracleLower (i oracle : Nat) : Formula→Prop
  | .arith ..=>True
  | .row j ..=>j=oracle ∨ j<i
  | .conj A C | .disj A C=>oracleLower i oracle A ∧ oracleLower i oracle C
  | .all C | .ex C=>oracleLower i oracle C

theorem oracleTasksLower (i oracle base : Nat) (F : Formula) (h : oracleLower i oracle F)
    (tag : Nat) (C : Formula) (hc : (tag,C)∈oracleTasks base F) :
    oracleLower i oracle C := by
  induction F generalizing base tag C with
  | arith | row=>
    have e:=congrArg Prod.snd (List.mem_singleton.mp hc)
    simp at e; rw [e]; exact h
  | conj A D ihA ihD | disj A D ihA ihD=>
    simp only [oracleTasks,List.cons_append,List.mem_cons,List.mem_append] at hc
    rcases hc with hc|hc|hc
    · exact congrArg (oracleLower i oracle) (congrArg Prod.snd hc) ▸ h
    · exact ihA _ h.1 _ _ hc
    · exact ihD _ h.2 _ _ hc
  | all A ih | ex A ih=>
    simp only [oracleTasks,List.mem_cons] at hc
    rcases hc with hc|hc
    · exact congrArg (oracleLower i oracle) (congrArg Prod.snd hc) ▸ h
    · exact ih _ h _ _ hc

theorem oracleNodeLower (i lt eq oracle tag : Nat) (C : Formula) (h : oracleLower i oracle C)
    (c : OracleClause) (hc : c∈oracleNodeClauses lt eq oracle tag C) : c.result.lower i := by
  cases C with
  | arith s ts b=>
    have e:=List.mem_singleton.mp hc
    subst c
    exact ⟨by trivial,by
      constructor
      · trivial
      · exact (envEvalLower _ _ _).mpr trivial⟩
  | row k t b=>
    by_cases he:k=oracle
    · subst k
      simp only [oracleNodeClauses,ite_true,List.mem_singleton] at hc
      subst c
      cases b <;> exact ⟨by trivial,by trivial,by trivial,by trivial,by trivial⟩
    · simp only [oracleNodeClauses,ite_eq_right he,List.mem_singleton] at hc
      subst c
      exact ⟨by trivial,by
        constructor
        · trivial
        · exact (envEvalLower _ _ _).mpr (h.resolve_left he)⟩
  | conj A D=>
    simp only [oracleNodeClauses,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl <;> exact ⟨by trivial,by trivial,by trivial,by trivial⟩
  | disj A D=>
    have e:=List.mem_singleton.mp hc; subst c
    exact ⟨by trivial,by trivial,by trivial,by trivial,⟨⟨by trivial,by trivial⟩,⟨by trivial,by trivial⟩⟩⟩
  | all A | ex A=>
    have e:=List.mem_singleton.mp hc; subst c
    exact ⟨by trivial,by trivial,by trivial,by trivial,by trivial⟩

theorem analyticGoodLower (i lt eq oracle : Nat) (F : Formula) (h : oracleLower i oracle F) :
    (analyticGood lt eq oracle F).lower i := by
  apply oracleGoodLower
  intro c hc
  rcases List.mem_cons.mp hc with hc|hc
  · subst c; exact ⟨by trivial,by trivial,by trivial⟩
  · obtain ⟨⟨tag,C⟩,ht,hc⟩:=List.mem_flatMap.mp hc
    exact oracleNodeLower i lt eq oracle tag C (oracleTasksLower i oracle 1 F h tag C ht) c hc

/-- The forward implication is now a literal finite ordinary-ID proof.
A chosen arithmetic witness for the root formula yields a missing
row member; the assignment itself is never built by proof search. -/
noncomputable def analyticNonmember (parity : GraphParity truth) (i lt eq oracle : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (W F H : Formula) (hLow : oracleLower i oracle F)
    (hB : B.operator i=relationOperator i (oracleTableRel (analyticGood lt eq oracle F)))
    (hi : i<B.operators.length) (root u : NTerm) (ρ : Nat→NTerm)
    (hT : RootTruth B truth oracle W F H root ρ) :
    Derives B truth [H,graphAtom pathSingletonPR [root] u] (.row i u false) := by
  apply oraclePrefixNonmember parity i lt eq _ (analyticEntryTemplate eq oracle W F) H
    (oracleGoodScope _ _ _) (analyticGoodLower i lt eq oracle F hLow) hB hi hLt hEq
    (analyticEntryTotalProof parity eq oracle hEq W F) root u ρ
  intro σ u
  exact oracleGoodFromPrefix parity lt eq _ hLt hEq _ (H.subst σ) (root.subst σ) u _
    (fun c hc=>clauseCorrectSubst lt eq _ H root ρ c
      (analyticClauseCorrect parity lt eq oracle hLt hEq W F H root ρ hT c hc) σ)

#print axioms analyticNonmember
end ParameterFreeReaders.Buchholz.ID.ND
