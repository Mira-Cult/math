import ParameterFreeReaders.BuchholzIDLogicalReplace

namespace ParameterFreeReaders.Buchholz.ID

theorem OrdinaryRule.minorClosed (B : Bank) (hB : B.scoped) (r : OrdinaryRule)
    (hr : r.logical B) (n : Nat) : ∀ p∈r.minor B n,p.free=[] := by
  intro p hp
  cases r with
  | conj A C =>
    change p∈(if n=0 then [A] else [C]) at hp
    split at hp
    · have he := List.mem_singleton.mp hp; subst p; exact hr.1
    · have he := List.mem_singleton.mp hp; subst p; exact hr.2
  | disj A C b =>
    have he := List.mem_singleton.mp hp
    subst p
    cases b <;> first | exact hr.1 | exact hr.2
  | all A =>
    have he := List.mem_singleton.mp hp; subst p
    exact A.closedAt (.num n) hr rfl
  | ex A t =>
    have he := List.mem_singleton.mp hp; subst p
    exact A.closedAt t hr.1 hr.2
  | closure i t =>
    have he := List.mem_singleton.mp hp; subst p
    apply (B.operator i).closedAt t _ hr.2
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    have h := B.operatorUnary hB i (v+1) (mem_bindFree.mp hv)
    omega
  | cut C =>
    change p∈(if n=0 then [C] else [C.neg]) at hp
    split at hp
    · have he := List.mem_singleton.mp hp; subst p; exact hr.2
    · have he := List.mem_singleton.mp hp; subst p; rw [Formula.free_neg]; exact hr.2

theorem OrdinaryRule.replaceLogical (B : Bank) (r : OrdinaryRule) (c : ReplaceContext)
    (hr : r.logical B) (hc : c.logical) : (r.replace c).logical B := by
  unfold OrdinaryRule.replace
  split
  · cases r with
    | conj A D | disj A D right =>
      exact ⟨A.closedReplace c.F c.i hr.1 hc.2.1,D.closedReplace c.F c.i hr.2 hc.2.1⟩
    | all A => exact A.replaceUnary c.F c.i hr hc.2.1
    | ex A t => exact ⟨A.replaceUnary c.F c.i hr.1 hc.2.1,hr.2⟩
    | closure i t | cut C => exact hr
  · exact hr

theorem ReplaceContext.memResultSelected (c : ReplaceContext) (B : Bank)
    (Γ : Sequent) {p : Formula} (hp : p∈c.selected) :
    p.replace c.i c.F∈c.result B Γ :=
  List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨p,hp,rfl⟩))))

theorem ReplaceContext.memResultUnselected (c : ReplaceContext) (B : Bank)
    {Γ : Sequent} {p : Formula} (hp : p∈Γ) (hn : p∉c.selected) :
    p∈c.result B Γ :=
  List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl (Sequent.mem_remove.mpr ⟨hp,hn⟩))))

theorem ReplaceContext.memResultLower (c : ReplaceContext) (B : Bank)
    {Γ : Sequent} {p : Formula} (hp : p∈Γ) (hl : p.lower c.i) :
    p∈c.result B Γ := by
  by_cases hs : p∈c.selected
  · have he := c.memResultSelected B Γ hs
    rw [p.replaceLower c.F c.i hl] at he
    exact he
  · exact c.memResultUnselected B hp hs

theorem OrdinaryRule.selectedSingleton (r : OrdinaryRule) (c : ReplaceContext)
    {p : Formula} (hr : r.principal=[p]) : r.selected c=true ↔ p∈c.selected := by
  simp [OrdinaryRule.selected,hr]

theorem OrdinaryRule.closureSelectedBelow (_B : Bank) (c : ReplaceContext) (j : Nat) (t : NTerm)
    (hp : (OrdinaryRule.closure j t).principal.positive c.i)
    (hs : (OrdinaryRule.closure j t).selected c=true)
    (hn : (OrdinaryRule.closure j t).principalClosure c=false) : j<c.i := by
  have hpos : (Formula.row j t true).pos c.i := hp _ (by simp [OrdinaryRule.principal])
  rcases hpos with h|⟨he,_⟩
  · exact h
  · subst j
    have hm := (OrdinaryRule.selectedSingleton (.closure c.i t) c rfl).mp hs
    simp [OrdinaryRule.principalClosure,hm] at hn

theorem OrdinaryRule.replacePrincipal (B : Bank) (c : ReplaceContext) (r : OrdinaryRule)
    (Γ : Sequent) (hg : r.principal.Sub Γ) (hp : r.principal.positive c.i)
    (hn : r.principalClosure c=false) :
    (r.replace c).principal.Sub (c.result B Γ) := by
  cases hs : r.selected c
  · unfold OrdinaryRule.replace
    rw [hs]
    intro a ha
    apply c.memResultUnselected B (hg a ha)
    intro hm
    have he : r.selected c=true := by
      simp only [OrdinaryRule.selected,List.any_eq_true]
      exact ⟨a,ha,by simpa [List.contains_iff_mem] using hm⟩
    rw [hs] at he
    cases he
  · simp only [OrdinaryRule.replace,hs,↓reduceIte]
    cases r with
    | conj A D =>
      intro a hm; have he := List.mem_singleton.mp hm; subst a
      exact c.memResultSelected B Γ ((OrdinaryRule.selectedSingleton (.conj A D) c rfl).mp hs)
    | disj A D right =>
      intro a hm; have he := List.mem_singleton.mp hm; subst a
      exact c.memResultSelected B Γ ((OrdinaryRule.selectedSingleton (.disj A D right) c rfl).mp hs)
    | all A =>
      intro a hm; have he := List.mem_singleton.mp hm; subst a
      exact c.memResultSelected B Γ ((OrdinaryRule.selectedSingleton (.all A) c rfl).mp hs)
    | ex A t =>
      intro a hm; have he := List.mem_singleton.mp hm; subst a
      exact c.memResultSelected B Γ ((OrdinaryRule.selectedSingleton (.ex A t) c rfl).mp hs)
    | closure j t =>
      intro a hm; have he := List.mem_singleton.mp hm; subst a
      exact c.memResultLower B (hg _ (by simp [OrdinaryRule.principal]))
        (OrdinaryRule.closureSelectedBelow B c j t hp hs hn)
    | cut C => intro a ha; cases ha

theorem OrdinaryRule.replaceMinor (B : Bank) (c : ReplaceContext) (r : OrdinaryRule)
    (hc : c.logical) (hp : r.principal.positive c.i)
    (hn : r.principalClosure c=false) (hs : r.selected c=true) (n : Nat) :
    (r.replace c).minor B n=(r.minor B n).map (fun p=>p.replace c.i c.F) := by
  simp only [OrdinaryRule.replace,hs,↓reduceIte]
  cases r with
  | conj A D => by_cases h : n=0 <;> simp [OrdinaryRule.minor,h]
  | disj A D right => cases right <;> rfl
  | all A => simp [OrdinaryRule.minor,Formula.replaceAt _ _ _ _ hc.2.1]
  | ex A t => simp [OrdinaryRule.minor,Formula.replaceAt _ _ _ _ hc.2.1]
  | closure j t =>
    have hj := OrdinaryRule.closureSelectedBelow B c j t hp hs hn
    have hA : (B.operator j).pos j := by
      cases h : B.operators[j]? with
      | none => simp [Bank.operator,h,Formula.pos]
      | some A => simpa [Bank.operator,h] using B.positive j A h
    have hl := Formula.pos_lower _ hj hA
    have ht : ((B.operator j).at t).lower c.i := (Formula.lower_subst _ _ _).2 hl
    simp [OrdinaryRule.minor,Formula.replaceLower _ _ _ ht]
  | cut C => simp [OrdinaryRule.selected,OrdinaryRule.principal] at hs

#print axioms OrdinaryRule.replaceMinor
#print axioms OrdinaryRule.replacePrincipal

end ParameterFreeReaders.Buchholz.ID
