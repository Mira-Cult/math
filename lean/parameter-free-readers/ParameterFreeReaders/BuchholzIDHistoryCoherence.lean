import ParameterFreeReaders.BuchholzIDHistoryPlan

namespace ParameterFreeReaders.Buchholz.ID

theorem getSomeBound {xs : List Nat} {i x : Nat} (h : xs[i]?=some x) : i<xs.length := by
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp h
  exact hi

theorem Marked.appendRight {truth : Nat → List Nat → Bool} {r : Nat} {xs : List Nat}
    {A : Formula} (h : Marked truth r xs A) (ys : List Nat) : Marked truth r (xs++ys) A := by
  cases h with
  | literal s args b h => exact .literal s args b h
  | point x hx => exact .point x (List.mem_append.mpr (Or.inl hx))
  | universal x hx => exact .universal x (List.mem_append.mpr (Or.inl hx))
  | clause i x y hx hy =>
    exact .clause i x y (by rw [List.getElem?_append_left (getSomeBound hx),hx])
      (by rw [List.getElem?_append_left (getSomeBound hy),hy])

/-- Once a plan chooses an index, appending points cannot change it:
the first occurrence of its universal origin is preserved. -/
theorem historyPlanSomeAppend (truth : Nat → List Nat → Bool) (r : Nat) (xs ys : List Nat)
    (e : Exposure) (n : Nat) (he : historyPlan truth xs e=some n)
    (hmark : ∀ a∈e.principal,Marked truth r xs a) :
    historyPlan truth (xs++ys) e=some n := by
  cases e with
  | ax | high => cases he
  | rep => exact he
  | ordinary rule p =>
    cases rule with
    | all A =>
      have h : Marked truth r xs (.all A) := hmark _ (by simp [Exposure.principal,OrdinaryRule.principal])
      obtain ⟨x,hx,rfl⟩ := h.univ
      simp only [historyPlan,decodeUniversal] at he ⊢
      rw [List.idxOf_append]
      simp only [hx,↓reduceIte]
      rw [List.getElem?_append_left (getSomeBound he)]
      exact he
    | cut C => cases C <;> exact he
    | _ => exact he

/-- A suspended universal resumes with precisely the next new point. -/
theorem Suspended.resume {r : Nat} {xs : List Nat} {e : Exposure}
    (h : Suspended r xs e) (truth : Nat → List Nat → Bool) (y : Nat) :
    historyPlan truth (xs++[y]) e=some y := by
  obtain ⟨x,A,p,rfl,hx,rfl,hn⟩ := h
  have hlt := List.idxOf_lt_length_of_mem hx
  have hge := List.getElem?_eq_none_iff.mp hn
  have he : xs.idxOf x+1=xs.length := by omega
  simp only [historyPlan,decodeUniversal,List.idxOf_append,hx,↓reduceIte,he]
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

#print axioms historyPlanSomeAppend
#print axioms Suspended.resume

end ParameterFreeReaders.Buchholz.ID
