import ParameterFreeReaders.BuchholzIDLogicalReduction

namespace ParameterFreeReaders.Buchholz.ID

theorem Formula.shiftParamsUnary (F : Formula) (hf : bindFree F.free=[]) :
    F.shiftParams=F := by
  rw [Formula.shiftParams,Formula.rename_as_subst]
  calc
    F.subst (NTerm.var ∘ renLift Nat.succ)=F.subst NTerm.var := by
      apply Formula.subst_congr
      intro n hn
      cases n with
      | zero => rfl
      | succ n =>
        have he := mem_bindFree.mpr hn
        rw [hf] at he
        cases he
    _=F := F.subst_var

theorem Formula.replaceAt (A F : Formula) (i : Nat) (t : NTerm)
    (hf : bindFree F.free=[]) :
    (A.replace i F.shiftParams).at t=(A.at t).replace i F := by
  simp only [Formula.at,Formula.replaceSubst]
  rw [F.shiftParamsUnary hf]
  apply congrArg (fun p=>(A.subst (argSub t)).replace i p)
  apply Formula.unarySubst
  intro n hn
  cases n with
  | zero => rfl
  | succ n =>
    have he := mem_bindFree.mpr hn
    rw [hf] at he
    cases he

theorem Formula.replaceUnary (A F : Formula) (i : Nat) (ha : bindFree A.free=[])
    (hf : bindFree F.free=[]) : bindFree (A.replace i F.shiftParams).free=[] := by
  rw [F.shiftParamsUnary hf]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  rcases A.freeReplace F i (mem_bindFree.mp hv) with h|h
  · have he := mem_bindFree.mpr h; rw [ha] at he; cases he
  · rw [hf] at h; cases h

theorem Formula.lower_of_pos_neg (A : Formula) (i : Nat) (h : A.pos i)
    (hn : A.neg.pos i) : A.lower i := by
  induction A with
  | arith => trivial
  | row j t b =>
    cases b <;> simp_all [Formula.pos,Formula.neg,Formula.lower]
  | conj a b ia ib | disj a b ia ib =>
    exact ⟨ia h.1 hn.1,ib h.2 hn.2⟩
  | all a ia | ex a ia => exact ia h hn

def ReplaceContext.result (c : ReplaceContext) (B : Bank) (Γ : Sequent) : Sequent :=
  B.closureFailure c.i c.F :: Γ.selectedReplace c.selected c.i c.F

def ReplaceContext.logical (c : ReplaceContext) : Prop :=
  c.F.lower c.i ∧ bindFree c.F.free=[] ∧ c.selected.positive c.i ∧
    ∀ p∈c.selected,p.free=[]

theorem ReplaceContext.result_mono (c : ReplaceContext) (B : Bank)
    {Γ Δ : Sequent} (h : Γ.Sub Δ) : (c.result B Γ).Sub (c.result B Δ) := by
  intro p hp
  rcases List.mem_cons.mp hp with h|hp
  · exact List.mem_cons.mpr (Or.inl h)
  · apply List.mem_cons.mpr
    apply Or.inr
    rcases List.mem_append.mp hp with hp|hp
    · exact List.mem_append.mpr (Or.inl (Sequent.remove_sub_remove h p hp))
    · exact List.mem_append.mpr (Or.inr hp)

theorem ReplaceContext.result_retained (c : ReplaceContext) (B : Bank)
    {Γ Ξ Δ : Sequent} (h : Δ.Sub (Γ++Ξ)) :
    (c.result B Δ).Sub (c.result B Γ++Ξ) := by
  intro p hp
  rcases List.mem_cons.mp hp with hp|hp
  · exact List.mem_append.mpr (Or.inl (List.mem_cons.mpr (Or.inl hp)))
  · rcases List.mem_append.mp hp with hp|hp
    · obtain ⟨hm,hn⟩ := Sequent.mem_remove.mp hp
      rcases List.mem_append.mp (h p hm) with hp|hp
      · exact List.mem_append.mpr (Or.inl (List.mem_cons.mpr (Or.inr (List.mem_append.mpr
          (Or.inl (Sequent.mem_remove.mpr ⟨hp,hn⟩))))))
      · exact List.mem_append.mpr (Or.inr hp)
    · exact List.mem_append.mpr (Or.inl (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr hp)))))

theorem ReplaceContext.result_extended (c : ReplaceContext) (B : Bank)
    {Γ Ξ Δ : Sequent} (h : Δ.Sub (Γ++Ξ)) :
    ((c.extend Ξ).result B Δ).Sub (c.result B Γ++Ξ.map (fun p=>p.replace c.i c.F)) := by
  intro p hp
  rcases List.mem_cons.mp hp with hp|hp
  · exact List.mem_append.mpr (Or.inl (List.mem_cons.mpr (Or.inl hp)))
  · rcases List.mem_append.mp hp with hp|hp
    · obtain ⟨hm,hn⟩ := Sequent.mem_remove.mp hp
      rcases List.mem_append.mp (h p hm) with hp|hp
      · exact List.mem_append.mpr (Or.inl (List.mem_cons.mpr (Or.inr (List.mem_append.mpr
          (Or.inl (Sequent.mem_remove.mpr ⟨hp,fun hs=>hn (List.mem_append.mpr (Or.inl hs))⟩))))))
      · exact False.elim (hn (List.mem_append.mpr (Or.inr hp)))
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
      rcases List.mem_append.mp ha with ha|ha
      · exact List.mem_append.mpr (Or.inl (List.mem_cons.mpr (Or.inr (List.mem_append.mpr
          (Or.inr (List.mem_map.mpr ⟨a,ha,rfl⟩))))))
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a,ha,rfl⟩))

theorem ReplaceContext.logicalExtend {c : ReplaceContext} (h : c.logical) (Ξ : Sequent)
    (hp : Ξ.positive c.i) (hc : ∀ p∈Ξ,p.free=[]) : (c.extend Ξ).logical := by
  refine ⟨h.1,h.2.1,Sequent.positive_append h.2.2.1 hp,?_⟩
  intro p hm
  rcases List.mem_append.mp hm with hm|hm
  · exact h.2.2.2 p hm
  · exact hc p hm

theorem ReplaceContext.closedSelected {c : ReplaceContext} (h : c.logical) :
    c.selected.free=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  obtain ⟨p,hp,hv⟩ := List.mem_flatMap.mp hv
  rw [h.2.2.2 p hp] at hv
  cases hv

theorem ReplaceContext.wrapLogical {B : Bank} {truth : Nat → List Nat → Bool}
    (c : ReplaceContext) (hc : c.logical) (q : Proof) (hq : LogicalIndex B truth c.i q) :
    LogicalValid B truth (c.wrap q) ∧ (c.wrap q).closed := by
  obtain ⟨r,rfl,hd,hp,hcl,hv⟩ := hq
  have hs := ReplaceContext.closedSelected hc
  have hf := hc.2.1
  change r.free=[] at hcl
  exact ⟨⟨hc.1,hc.2.2.1,⟨r,rfl,hd,hp,hcl⟩,⟨hd,hp,hv⟩⟩,
    by simp [ReplaceContext.wrap,Proof.closed,Proof.free,hf,hs,hcl]⟩

theorem LogicalChild.index {B : Bank} {truth : Nat → List Nat → Bool} {Γ : Sequent}
    {q : Proof} (h : LogicalChild B truth Γ q) {i : Nat} (hs : RawIndex i q) :
    LogicalIndex B truth i q := by
  obtain ⟨r,rfl⟩ := hs
  exact ⟨r,rfl,h.1.1,h.1.2.1,h.2.1,h.1.2.2⟩

theorem ReplaceContext.wrapRetained {B : Bank} {truth : Nat → List Nat → Bool}
    (c : ReplaceContext) (hc : c.logical) {q : Proof} {Γ Ξ : Sequent}
    (h : LogicalChild B truth (Γ++Ξ) q) (hs : RawIndex c.i q) :
    LogicalChild B truth (c.result B Γ++Ξ) (c.wrap q) :=
  let h' := c.wrapLogical hc q (h.index hs)
  ⟨h'.1,h'.2,c.result_retained B h.2.2⟩

theorem ReplaceContext.wrapExtended {B : Bank} {truth : Nat → List Nat → Bool}
    (c : ReplaceContext) (hc : c.logical) {q : Proof} {Γ Ξ : Sequent}
    (h : LogicalChild B truth (Γ++Ξ) q) (hs : RawIndex c.i q)
    (hp : Ξ.positive c.i) (hcl : ∀ p∈Ξ,p.free=[]) :
    LogicalChild B truth (c.result B Γ++Ξ.map (fun p=>p.replace c.i c.F)) ((c.extend Ξ).wrap q) :=
  let h' := (c.extend Ξ).wrapLogical (ReplaceContext.logicalExtend hc Ξ hp hcl) q (h.index hs)
  ⟨h'.1,h'.2,c.result_extended B h.2.2⟩

#print axioms ReplaceContext.wrapRetained
#print axioms ReplaceContext.wrapExtended

end ParameterFreeReaders.Buchholz.ID
