import ParameterFreeReaders.BuchholzIDLogicalSource

namespace ParameterFreeReaders.Buchholz.ID

theorem Formula.free_neg (p : Formula) : p.neg.free=p.free := by
  induction p <;> simp [Formula.neg,Formula.free, *]

theorem Formula.freeAt (A : Formula) (t : NTerm) {v : Nat}
    (hv : v∈(A.at t).free) : v∈t.free ∨ v∈bindFree A.free := by
  obtain ⟨n,hn,hw⟩ := A.free_subst (argSub t) hv
  cases n with
  | zero => exact Or.inl hw
  | succ n =>
    have he : v=n := by simpa [argSub,NTerm.free] using hw
    subst v
    exact Or.inr (mem_bindFree.mpr hn)

theorem Formula.freeReplace (A F : Formula) (i : Nat) {v : Nat}
    (hv : v∈(A.replace i F).free) : v∈A.free ∨ v∈bindFree F.free := by
  induction A generalizing F v with
  | arith => exact Or.inl hv
  | row j t pos =>
    by_cases he : j=i
    · subst j
      have hh : v∈(F.at t).free := by cases pos <;> simpa [Formula.replace,free_neg] using hv
      exact Formula.freeAt F t hh
    · exact Or.inl (by simpa [Formula.replace,he] using hv)
  | conj a b ia ib | disj a b ia ib =>
    rcases List.mem_append.mp hv with ha|hb
    · rcases ia F ha with h|h
      · exact Or.inl (List.mem_append.mpr (Or.inl h))
      · exact Or.inr h
    · rcases ib F hb with h|h
      · exact Or.inl (List.mem_append.mpr (Or.inr h))
      · exact Or.inr h
  | all a ia | ex a ia =>
    have hh : v+1∈(a.replace i F.shiftParams).free := mem_bindFree.mp hv
    rcases ia F.shiftParams hh with ha|hf
    · exact Or.inl (mem_bindFree.mpr ha)
    · obtain ⟨n,hn,he⟩ := F.free_rename (renLift Nat.succ) (mem_bindFree.mp hf)
      cases n with
      | zero => cases he
      | succ n =>
        have h : n=v := by simp [renLift] at he; omega
        subst n
        exact Or.inr (mem_bindFree.mpr hn)

theorem Formula.closedAt (A : Formula) (t : NTerm) (ha : bindFree A.free=[])
    (ht : t.free=[]) : (A.at t).free=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  rcases A.freeAt t hv with h|h <;> simp_all

theorem Formula.closedReplace (A F : Formula) (i : Nat) (ha : A.free=[])
    (hf : bindFree F.free=[]) : (A.replace i F).free=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  rcases A.freeReplace F i hv with h|h <;> simp_all

theorem Formula.freeInductionFailure (F : Formula) {v : Nat}
    (hv : v∈F.inductionFailure.free) : v∈bindFree F.free := by
  have h : v+1∈F.free ++ (F.shiftParams.at (.succ (.var 0))).neg.free := mem_bindFree.mp hv
  rw [free_neg] at h
  rcases List.mem_append.mp h with hf|hf
  · exact mem_bindFree.mpr hf
  · rcases F.shiftParams.freeAt (.succ (.var 0)) hf with ht|hs
    · simp [NTerm.succ,NTerm.free,NTerm.add] at ht
    · obtain ⟨n,hn,he⟩ := F.free_rename (renLift Nat.succ) (mem_bindFree.mp hs)
      cases n with
      | zero => cases he
      | succ n =>
        have h : n=v := by simp [renLift] at he; omega
        subst n
        exact mem_bindFree.mpr hn

theorem Bank.freeClosureFailure (B : Bank) (hB : B.scoped) (i : Nat) (F : Formula)
    {v : Nat} (hv : v∈(B.closureFailure i F).free) : v∈bindFree F.free := by
  have h : v+1∈((B.operator i).replace i F.shiftParams).free ++ F.neg.free := mem_bindFree.mp hv
  rw [Formula.free_neg] at h
  rcases List.mem_append.mp h with ha|hf
  · rcases (B.operator i).freeReplace F.shiftParams i ha with ho|hs
    · have he := B.operatorUnary hB i _ ho
      omega
    · obtain ⟨n,hn,he⟩ := F.free_rename (renLift Nat.succ) (mem_bindFree.mp hs)
      cases n with
      | zero => cases he
      | succ n =>
        have he' : n=v := by simp [renLift] at he; omega
        subst n
        exact mem_bindFree.mpr hn
  · exact mem_bindFree.mpr hf

theorem Formula.freeConjunct (C : Formula) (n : Nat) {v : Nat}
    (hv : v∈(C.conjunct n).free) : v∈C.free := by
  cases C with
  | conj a b =>
    change v∈(if n=0 then a else b).free at hv
    split at hv
    · exact List.mem_append.mpr (Or.inl hv)
    · exact List.mem_append.mpr (Or.inr hv)
  | all a =>
    rcases a.freeAt (.num n) hv with h|h
    · cases h
    · exact h
  | _ => exact hv

/-- Every free variable of an end-sequent formula really occurs in the
finite source proof. The universal rule uses its eigenvariable guard. -/
theorem Proof.sequentFree (B : Bank) (hB : B.scoped) (truth : Nat → List Nat → Bool)
    (h : Proof) (hh : LogicalValid B truth h) (p : Formula) (hp : p∈h.sequent B)
    {v : Nat} (hv : v∈p.free) : v∈h.free := by
  induction h generalizing p v with
  | ax Γ => exact List.mem_flatMap.mpr ⟨p,hp,hv⟩
  | conj A C x y ix iy =>
    rcases List.mem_cons.mp hp with rfl|hp
    · simp only [Proof.free,List.mem_append]
      rcases List.mem_append.mp hv with hv|hv <;> simp [hv]
    · rcases List.mem_append.mp hp with hp|hp
      · have h := ix hh.1 p (Sequent.mem_remove.mp hp).1 hv
        simp [Proof.free,h]
      · have h := iy hh.2 p (Sequent.mem_remove.mp hp).1 hv
        simp [Proof.free,h]
  | disj A C r h ih =>
    rcases List.mem_cons.mp hp with rfl|hp
    · simp only [Proof.free,List.mem_append]
      rcases List.mem_append.mp hv with hv|hv <;> simp [hv]
    · have h := ih hh p (Sequent.mem_remove.mp hp).1 hv
      simp [Proof.free,h]
  | all A h ih =>
    rcases List.mem_cons.mp hp with rfl|hp
    · exact mem_bindFree.mpr (List.mem_append.mpr (Or.inl (mem_bindFree.mp hv)))
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      obtain ⟨n,hn,he⟩ := q.free_rename dropRen hv
      cases n with
      | zero => exact False.elim (hh.2.2 (List.mem_flatMap.mpr ⟨q,hq,hn⟩))
      | succ n =>
        change n=v at he; subst n
        exact mem_bindFree.mpr (List.mem_append.mpr (Or.inr (ih hh.2.1 q (Sequent.mem_remove.mp hq).1 hn)))
  | ex A t h ih =>
    rcases List.mem_cons.mp hp with rfl|hp
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hv)))
    · exact List.mem_append.mpr (Or.inr (ih hh p (Sequent.mem_remove.mp hp).1 hv))
  | closure i t h ih =>
    rcases List.mem_cons.mp hp with rfl|hp
    · exact List.mem_append.mpr (Or.inl hv)
    · exact List.mem_append.mpr (Or.inr (ih hh.2 p (Sequent.mem_remove.mp hp).1 hv))
  | ind F t =>
    simp only [Proof.sequent,List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · rw [Formula.free_neg] at hv
      rcases F.freeAt (.num 0) hv with h|h
      · cases h
      · exact List.mem_append.mpr (Or.inl h)
    · exact List.mem_append.mpr (Or.inl (F.freeInductionFailure hv))
    · rcases F.freeAt t hv with h|h
      · exact List.mem_append.mpr (Or.inr h)
      · exact List.mem_append.mpr (Or.inl h)
  | least i F t =>
    simp only [Proof.sequent,List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact List.mem_append.mpr (Or.inr hv)
    · exact List.mem_append.mpr (Or.inl (B.freeClosureFailure hB i F hv))
    · rcases F.freeAt t hv with h|h
      · exact List.mem_append.mpr (Or.inr h)
      · exact List.mem_append.mpr (Or.inl h)
  | J C n h ih =>
    rcases List.mem_cons.mp hp with rfl|hp
    · exact List.mem_append.mpr (Or.inl (C.freeConjunct n hv))
    · exact List.mem_append.mpr (Or.inr (ih hh.2.2 p (Sequent.mem_remove.mp hp).1 hv))
  | R C x y ix iy =>
    rcases List.mem_append.mp hp with hp|hp
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (ix hh.2.1 p (Sequent.mem_remove.mp hp).1 hv))))
    · exact List.mem_append.mpr (Or.inr (iy hh.2.2 p (Sequent.mem_remove.mp hp).1 hv))
  | S i F Pi h ih =>
    rcases List.mem_cons.mp hp with rfl|hp
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (B.freeClosureFailure hB i F hv))))
    · rcases List.mem_append.mp hp with hp|hp
      · exact List.mem_append.mpr (Or.inr (ih hh.2.2.2 p (Sequent.mem_remove.mp hp).1 hv))
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        rcases q.freeReplace F i hv with hqv|hf
        · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨q,hq,hqv⟩))))
        · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hf)))
  | E h ih => exact ih hh p hp hv
  | D i h ih => exact ih hh.2.2 p hp hv

theorem Proof.closedSequent (B : Bank) (hB : B.scoped) (truth : Nat → List Nat → Bool)
    (h : Proof) (hv : LogicalValid B truth h) (hc : h.closed) :
    ∀ p∈h.sequent B,p.free=[] := by
  intro p hp
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv'
  have hm := h.sequentFree B hB truth hv p hp hv'
  rw [hc] at hm
  cases hm

theorem Formula.freeShiftParams (A : Formula) {v : Nat}
    (hv : v∈A.shiftParams.free) : v=0 ∨ ∃ n∈A.free,n≠0 ∧ v=n+1 := by
  obtain ⟨n,hn,he⟩ := A.free_rename (renLift Nat.succ) hv
  cases n with
  | zero => exact Or.inl he.symm
  | succ n => exact Or.inr ⟨n+1,hn,by omega,he.symm⟩

theorem Formula.freeShiftBind (A : Formula) {v : Nat}
    (hv : v∈bindFree A.shiftParams.free) : ∃ n∈A.free,v=n ∧ n≠0 := by
  rcases A.freeShiftParams (mem_bindFree.mp hv) with h|⟨n,hn,hn0,he⟩
  · omega
  · exact ⟨n,hn,by omega,hn0⟩

theorem Proof.identityFree (A : Formula) {v : Nat}
    (hv : v∈(identity A).free) : v∈A.free := by
  induction A generalizing v with
  | arith sym args pos =>
    simpa [identity,Proof.free,Sequent.free,Formula.free] using hv
  | row i t pos =>
    simpa [identity,Proof.free,Sequent.free,Formula.free] using hv
  | conj A C ia ic | disj A C ia ic =>
    simp only [identity,Proof.free,Formula.free_neg,List.mem_append] at hv
    simp only [Formula.free,List.mem_append]
    rcases hv with ((ha|hc)|((ha|hc)|ha))|((ha|hc)|hc)
    · exact Or.inl ha
    · exact Or.inr hc
    · exact Or.inl ha
    · exact Or.inr hc
    · exact Or.inl (ia ha)
    · exact Or.inl ha
    · exact Or.inr hc
    · exact Or.inr (ic hc)
  | all A ia | ex A ia =>
    simp only [identity,Proof.free,Formula.free_neg] at hv
    have hv' := mem_bindFree.mp hv
    simp only [List.mem_append,NTerm.free] at hv'
    rcases hv' with h|((h|h)|h)
    · exact mem_bindFree.mpr h
    · obtain ⟨n,hn,he,_⟩ := Formula.freeShiftBind _ h
      try rw [Formula.free_neg] at hn
      rw [←he] at hn
      exact mem_bindFree.mpr hn
    · simp at h
    · exact mem_bindFree.mpr (ia h)

theorem Proof.identityClosed (A : Formula) (ha : A.free=[]) : (identity A).closed := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  have h := identityFree A hv
  rw [ha] at h
  cases h

theorem Proof.inductionFree (F : Formula) (n : Nat) {v : Nat}
    (hv : v∈(inductionProof F n).free) : v∈bindFree F.free := by
  induction n with
  | zero =>
    rcases F.freeAt (.num 0) (identityFree _ hv) with h|h
    · cases h
    · exact h
  | succ n ih =>
    simp only [inductionProof,Proof.free,Formula.inductionFailure] at hv
    simp only [List.mem_append,NTerm.free,List.not_mem_nil,or_false] at hv
    rcases hv with h|(((h|h)|h)|h)
    · exact F.freeInductionFailure h
    · rcases F.freeAt (.num n) h with h|h
      · cases h
      · exact h
    · rw [Formula.free_neg] at h
      rcases F.freeAt (.num (n+1)) h with h|h
      · cases h
      · exact h
    · exact ih h
    · rcases F.freeAt (.num (n+1)) (identityFree _ h) with h|h
      · cases h
      · exact h

theorem Proof.inductionClosed (F : Formula) (n : Nat) (hf : bindFree F.free=[]) :
    (inductionProof F n).closed := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  have h := inductionFree F n hv
  rw [hf] at h
  cases h

#print axioms Proof.identityClosed
#print axioms Proof.inductionClosed

#print axioms Proof.sequentFree
#print axioms Proof.closedSequent

#print axioms Formula.freeReplace
#print axioms Formula.freeInductionFailure
#print axioms Bank.freeClosureFailure

end ParameterFreeReaders.Buchholz.ID
