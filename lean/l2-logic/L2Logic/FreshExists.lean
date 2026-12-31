import L2Logic.AlphaRename

set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls
variable {T : L2.Form→Prop} {Γ : List L2.Form}

/-- Open a literal existential using a fresh variable with arbitrary
additional names avoided. Every branch hypothesis is an original
substitution formula, not a new semantic witness predicate. -/
theorem withExistsFresh {x : Nat} {p goal : L2.Form} (d : D T Γ (.ex0 x p))
    (noShadow : x∉boundNums p) (avoid : List Nat)
    (branch : ∀ y, x≠y → y∉avoid → y∉p.freeNumVars → y∉boundNums p →
      D T (Γ++[p.subst0 x (.var y)]) goal) : D T Γ goal := by
  let vs:=x::(avoid++p.freeNumVars++boundNums p++Γ.flatMap L2.Form.freeNumVars++goal.freeNumVars)
  let y:=freshVar vs
  have h : y∉vs:=freshVar_not_mem vs
  have xy : x≠y:=by intro e; exact h (by simp [vs,e])
  have favoid : y∉avoid:=fun e=>h (by simp [vs,e])
  have fp : y∉p.freeNumVars:=fun e=>h (by simp [vs,e])
  have fb : y∉boundNums p:=fun e=>h (by simp [vs,e])
  have d' := ex0Rename xy fp noShadow fb d
  apply ex0Elim d' (branch y xy favoid fp fb)
  · intro f hf hm
    have e : y∈Γ.flatMap L2.Form.freeNumVars:=List.mem_flatMap.mpr ⟨f,hf,hm⟩
    exact h (by simp [vs,e])
  · intro hm; exact h (by simp [vs,hm])

#print axioms withExistsFresh
end L2Logic.ACA0.Context
