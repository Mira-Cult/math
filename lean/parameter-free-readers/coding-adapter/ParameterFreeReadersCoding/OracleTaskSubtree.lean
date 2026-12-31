import ParameterFreeReadersCoding.OracleTaskSyntax
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND

theorem oracleTaskSelf (tag : Nat) (F : Formula) : (tag,F)∈oracleTasks tag F := by
  cases F <;> simp [oracleTasks]

theorem oracleTaskSubtree (base : Nat) (F : Formula) (tag : Nat) (C : Formula)
    (h : (tag,C)∈oracleTasks base F) : ∀ x∈oracleTasks tag C, x∈oracleTasks base F := by
  induction F generalizing base tag C with
  | arith | row=>
    simp only [oracleTasks,List.mem_singleton,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩:=h
    exact fun x hx=>hx
  | conj A D ihA ihD | disj A D ihA ihD=>
    simp only [oracleTasks,List.cons_append,List.mem_cons,List.mem_append] at h
    rcases h with h|h|h
    · cases h
      exact fun x hx=>hx
    · intro x hx
      simp only [oracleTasks,List.cons_append,List.mem_cons,List.mem_append]
      exact Or.inr (Or.inl (ihA _ _ _ h x hx))
    · intro x hx
      simp only [oracleTasks,List.cons_append,List.mem_cons,List.mem_append]
      exact Or.inr (Or.inr (ihD _ _ _ h x hx))
  | all A ih | ex A ih=>
    simp only [oracleTasks,List.mem_cons] at h
    rcases h with h|h
    · cases h
      exact fun x hx=>hx
    · intro x hx
      simp only [oracleTasks,List.mem_cons]
      exact Or.inr (ih _ _ _ h x hx)

theorem oracleTaskLeft (base : Nat) (F A C : Formula) (tag : Nat) (b : Bool)
    (h : (tag,if b then Formula.conj A C else Formula.disj A C)∈oracleTasks base F) :
    (tag+1,A)∈oracleTasks base F := by
  apply oracleTaskSubtree _ _ _ _ h
  cases b <;> simp [oracleTasks,oracleTaskSelf]

theorem oracleTaskRight (base : Nat) (F A C : Formula) (tag : Nat) (b : Bool)
    (h : (tag,if b then Formula.conj A C else Formula.disj A C)∈oracleTasks base F) :
    (tag+1+oracleNodeCount A,C)∈oracleTasks base F := by
  apply oracleTaskSubtree _ _ _ _ h
  cases b <;> simp [oracleTasks,oracleTaskSelf]

theorem oracleTaskQuant (base : Nat) (F C : Formula) (tag : Nat) (b : Bool)
    (h : (tag,if b then Formula.all C else Formula.ex C)∈oracleTasks base F) :
    (tag+1,C)∈oracleTasks base F := by
  apply oracleTaskSubtree _ _ _ _ h
  cases b <;> simp [oracleTasks,oracleTaskSelf]

#print axioms oracleTaskSubtree
end ParameterFreeReaders.Buchholz.ID.ND
