import NativeReceiptTasks
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
open Aperture.MarkerAddress Aperture.MarkerAddress.Model Aperture.PRA.Rows
variable {X : Type} [Ops X] [Aperture.PRA.Model X]
theorem churchTaskTag (v i a k t : X)
    (h : at1 sourceRelPR v = O) (hi : i ≤ₚ at1 budgetRelPR v)
    (hp : run relWorkStepPR i (at1 initRelPR v) = S (consN (taskN 6 a Z k Z) t)) :
    tagN a = lit 3 := by
  obtain ⟨c,hc,hg,_⟩ := taskCase v i 6 a Z k Z t h hi hp
  change c ∈ churchCases at hc
  simp [churchCases] at hc
  rcases hc with rfl|rfl|rfl
  all_goals simp only [RC,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp] at hg
  all_goals task_guards
  · have he := litInj hg.1
    omega
  · have he := litInj hg.1
    omega
  · exact hg.2.1

theorem askTask (v i a b s d t : X)
    (h : at1 sourceRelPR v = O) (hi : i ≤ₚ at1 budgetRelPR v)
    (hp : run relWorkStepPR i (at1 initRelPR v) = S (consN (taskN 7 a b s d) t))
    (ha : tagN a = lit 5) (hf : tagN (l a) = lit 1) :
    tagN b = lit 2 ∧ l b = l a ∧ tagN (l (r b)) = lit 3 ∧ d ≠ Z := by
  obtain ⟨c,hc,hg,he⟩ := taskCase v i 7 a b s d t h hi hp
  have hn := taskNextBound v i 7 a b s d t h hi hp
  change c ∈ stepCases at hc
  simp [stepCases] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [RC,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp] at hg
  all_goals task_guards
  all_goals try
    have hc2 : tagN a = lit 2 := by first | exact hg.2.2.1 | exact hg.2.2.2.2.1
    rw [ha] at hc2
    have he := litInj hc2
    omega
  all_goals try
    have hc4 : tagN a = lit 4 := by first | exact hg.2.2.1 | exact hg.2.2.2.2.1
    rw [ha] at hc4
    have he := litInj hc4
    omega
  all_goals try
    have hb : tagN b = lit 2 := hg.2.2.2.2.2.1
    have hl : l b = l a := hg.2.2.2.2.2.2.1.symm
    have hd : d = forkN (l s) (lit 2) := hg.2.2.2.2.2.2.2.1
    rw [childStack] at he
    simp only [RC,churchT,mk,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at he
    task_guards
    have ha' := churchTaskTag v (S i) (l (r b)) (half (l s)) t h hn he
    exact ⟨hb,hl,ha',by rw [hd,forkN_eq]; exact Equations.nz _⟩
  rw [childStack] at he
  simp only [RC,stepT,mk,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at he
  task_guards
  exact False.elim (stepRejectTask v (S i) (l a) (l b) (l s) d t h hn he (.inl hf))

#print axioms churchTaskTag
#print axioms askTask

theorem shiftValueTask (v i a b t : X)
    (h : at1 sourceRelPR v = O) (hi : i ≤ₚ at1 budgetRelPR v)
    (hp : run relWorkStepPR i (at1 initRelPR v) = S (consN (taskN 2 a b Z Z) t))
    (ha : tagN a = lit 3) : tagN b = lit 3 := by
  obtain ⟨c,hc,hg,_⟩ := taskCase v i 2 a b Z Z t h hi hp
  change c ∈ tmShiftCases at hc
  simp [tmShiftCases,matching] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [RC,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp] at hg
  all_goals task_guards
  all_goals try
    have ht := hg.2.1
    rw [ha] at ht
    have he := litInj ht
    omega
  exact hg.2.2.1

theorem identitySubTask (v i a b u t : X)
    (h : at1 sourceRelPR v = O) (hi : i ≤ₚ at1 budgetRelPR v)
    (hp : run relWorkStepPR i (at1 initRelPR v) = S (consN (taskN 3 a b u Z) t))
    (ha : tagN a = lit 0) (h0 : half (l a) = Z)
    (hu : tagN u = lit 3) : tagN b = lit 3 := by
  obtain ⟨c,hc,hg,he⟩ := taskCase v i 3 a b u Z t h hi hp
  have hn := taskNextBound v i 3 a b u Z t h hi hp
  change c ∈ tmSubCases at hc
  simp [tmSubCases,matching,atVar] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [RC,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp] at hg
  all_goals task_guards
  all_goals try
    have ht := hg.2.1
    rw [ha] at ht
    have he := litInj ht
    omega
  all_goals try
    have ht := hg.2.2.1
    rw [h0] at ht
    change (Z:X) <ₚ Z at ht
    exact False.elim (notLT _ ht)
  rw [childStack] at he
  simp only [RC,tmSh,mk,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at he
  task_guards
  exact shiftValueTask v (S i) u b t h hn he hu

#print axioms identitySubTask

theorem betaIdentityTask (v i a b s d t : X)
    (h : at1 sourceRelPR v = O) (hi : i ≤ₚ at1 budgetRelPR v)
    (hp : run relWorkStepPR i (at1 initRelPR v) = S (consN (taskN 7 a b s d) t))
    (ha : tagN a = lit 2) (hf : tagN (l a) = lit 1)
    (hv : tagN (l (r a)) = lit 3)
    (hb : tagN (l (r (l a))) = lit 0) (h0 : half (l (l (r (l a)))) = Z) :
    tagN b = lit 3 ∧ d = Z := by
  obtain ⟨c,hc,hg,he⟩ := taskCase v i 7 a b s d t h hi hp
  have hn := taskNextBound v i 7 a b s d t h hi hp
  change c ∈ stepCases at hc
  simp [stepCases] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [RC,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp] at hg
  all_goals task_guards
  all_goals try
    have hc4 : tagN a = lit 4 := by first | exact hg.2.2.1 | exact hg.2.2.2.2.1
    rw [ha] at hc4
    have he := litInj hc4
    omega
  all_goals try
    have hc5 : tagN a = lit 5 := hg.2.2.2.2.1
    rw [ha] at hc5
    have he := litInj hc5
    omega
  all_goals try
    rw [childStack] at he
    simp only [RC,tmSu,mk,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at he
    task_guards
    have hr := identitySubTask v (S i) (l (r (l a))) b (l (r a)) t h hn he hb h0 hv
    exact ⟨hr,hg.2.2.2.2.1⟩
  all_goals rw [childStack] at he
  all_goals simp only [RC,stepT,mk,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at he
  all_goals task_guards
  · exact False.elim (stepRejectTask v (S i) (l a) (l b) (l s) d t h hn he (.inl hf))
  all_goals exact False.elim (stepRejectTask v (S i) (l (r a)) (l (r b)) (l s) d t h hn he (.inr hv))
#print axioms betaIdentityTask
end NativeLongAsk.FinitePlan.Numeric
