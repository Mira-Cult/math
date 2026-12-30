import ArithmeticCalculus.Support
/-! Least syntactic grade, not logical minimality up to proof rewriting. -/
namespace DescentReview.Min
open Z3Source Z3Source.Support

variable {c : Ctx} {s : SortTy}

theorem allowed (h : c.allows s) : slots s ≤ c.length := of_decide_eq_true h

theorem num (x : NumTm) (h : x.wf c) : 1 ≤ c.length := by
  induction x with
  | var _ => exact allowed (s:=.nat) ((Bool.and_eq_true _ _).mp h).1
  | zero => exact allowed (s:=.nat) h
  | succ _ ih => exact ih h
  | add _ _ ih _ | mul _ _ ih _ => exact ih ((Bool.and_eq_true _ _).mp h).1

theorem termOn (x : Tm) (h : x.has c s) : term x ≤ c.length := by
  simp only [Tm.has,Bool.and_eq_true] at h
  cases x with
  | num v => exact num v h.1
  | setVar t i => exact allowed (s:=.set t) ((Bool.and_eq_true _ _).mp h.1).1

theorem formOn (x : Fm) (h : x.wf c) : formula x ≤ c.length := by
  induction x generalizing c with
  | bot => exact Nat.zero_le _
  | eq s x y | mem s x y =>
    simp only [Fm.wf,Bool.and_eq_true] at h
    simp only [formula,Nat.max_le]
    exact ⟨allowed h.1.1,termOn x h.1.2,termOn y h.2⟩
  | neg _ ih => exact ih h
  | and _ _ ih jh | or _ _ ih jh | imp _ _ ih jh =>
    simp only [Fm.wf,Bool.and_eq_true] at h
    exact Nat.max_le.mpr ⟨ih h.1,jh h.2⟩
  | all t _ ih | ex t _ ih =>
    simp only [Fm.wf,Bool.and_eq_true] at h
    exact Nat.max_le.mpr ⟨allowed h.1,by simpa only [Ctx.push_length] using ih h.2⟩

theorem listOn (xs : List Fm) (h : xs.all (Fm.wf c)) : formulas xs ≤ c.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    exact Nat.max_le.mpr ⟨formOn x h.1,ih h.2⟩

theorem seqOn (u : Seq) (h : u.wf c) : side u ≤ c.length := by
  simp only [Seq.wf,Bool.and_eq_true] at h
  exact Nat.max_le.mpr ⟨listOn _ h.1,listOn _ h.2⟩

theorem needed (p : Pf) (h : infer c p ≠ none) : proof p ≤ c.length := by
  induction p generalizing c with
  | id a =>
    simp only [infer] at h
    split at h
    · exact formOn a ‹a.wf c›
    · contradiction
  | botL => exact Nat.zero_le _
  | wkL a p i | wkR a p i | andL1 a p i | andL2 a p i | orR1 a p i | orR2 a p i =>
    simp only [infer] at h
    split at h
    · exact Nat.max_le.mpr ⟨formOn a ‹a.wf c›,i (by intro e; rw [e] at h; exact h rfl)⟩
    · contradiction
  | ctrL p i | ctrR p i | unfocusL _ p i | unfocusR _ p i
  | negL p i | negR p i | impR p i =>
    exact i (by intro e; simp [infer,e] at h)
  | cut a p q i j =>
    simp only [infer] at h
    split at h
    · exact Nat.max_le.mpr ⟨formOn a ‹a.wf c›,Nat.max_le.mpr
        ⟨i (by intro e; simp [e] at h),j (by intro e; cases ep : infer c p <;> simp [e,ep] at h)⟩⟩
    · contradiction
  | impL p q i j | andR p q i j | orL p q i j =>
    exact Nat.max_le.mpr ⟨i (by intro e; simp [infer,e] at h),
      j (by intro e; cases ep : infer c p <;> simp [infer,e,ep] at h)⟩
  | allL s a x p i | exR s a x p i =>
    simp only [infer] at h
    split at h
    · rename_i hs
      simp only [Bool.and_eq_true] at hs
      exact Nat.max_le.mpr ⟨allowed hs.1.1,Nat.max_le.mpr
        ⟨by simpa only [Ctx.push_length] using formOn a hs.1.2,
          Nat.max_le.mpr ⟨termOn x hs.2,i (by intro e; simp [e] at h)⟩⟩⟩
    · contradiction
  | allR s a u p i | exL s a u p i =>
    simp only [infer] at h
    split at h
    · rename_i hs
      simp only [Bool.and_eq_true] at hs
      have hp := i (c:=c.push s) (by intro e; simp [e] at h)
      rw [Ctx.push_length] at hp
      exact Nat.max_le.mpr ⟨allowed hs.1.1,Nat.max_le.mpr
        ⟨by simpa only [Ctx.push_length] using formOn a hs.1.2,
          Nat.max_le.mpr ⟨seqOn u hs.2,hp⟩⟩⟩
    · contradiction
  | comp s a | ind a =>
    simp only [infer] at h
    split at h
    · rename_i hs
      simp only [Bool.and_eq_true] at hs
      exact Nat.max_le.mpr ⟨allowed hs.1,by simpa only [Ctx.push_length] using formOn a hs.2⟩
    · contradiction
  | ext _ | pa _ =>
    simp only [infer] at h
    split at h
    · rename_i hs; exact allowed hs
    · contradiction
  | eqRefl s x =>
    simp only [infer] at h
    split at h
    · rename_i hs
      simp only [Bool.and_eq_true] at hs
      exact Nat.max_le.mpr ⟨allowed hs.1,termOn x hs.2⟩
    · contradiction
  | eqSubst s x y a =>
    simp only [infer] at h
    split at h
    · rename_i hs
      simp only [Bool.and_eq_true] at hs
      exact Nat.max_le.mpr ⟨allowed hs.1.1.1,Nat.max_le.mpr
        ⟨termOn x hs.1.1.2,Nat.max_le.mpr
          ⟨termOn y hs.1.2,by simpa only [Ctx.push_length] using formOn a hs.2⟩⟩⟩
    · contradiction

theorem iffChecked (k : Nat) (p : Pf) (q : Seq) :
    infer (Ctx.empty k) p = some q ↔ proof p ≤ k ∧ inferOmega p = some q := by
  constructor
  · intro h
    exact ⟨by simpa only [Ctx.empty,List.length_replicate] using
        needed (c:=Ctx.empty k) p (by rw [h];simp),
      (finiteSupport p q).mpr ⟨k,h⟩⟩
  · rintro ⟨b,h⟩
    have t : proof p ≤ level p := Nat.le_max_right _ _
    have f : infer (Ctx.empty k) p = inferOmega p := by
      apply sameCheck (k:=proof p) _ (Nat.le_refl _)
      exact ⟨by simpa [Ctx.empty] using b,by simpa [Ctx.empty] using t,
        by simp [Ctx.empty,List.take_replicate,Nat.min_eq_left b,Nat.min_eq_left t]⟩
    exact f.trans h

theorem exactGrade (p : Pf) (q : Seq) :
    infer (Ctx.empty (proof p - 2 + 2)) p = some q ↔ inferOmega p = some q := by
  rw [iffChecked,and_iff_right (show proof p ≤ proof p - 2 + 2 by omega)]

#print axioms needed
#print axioms iffChecked
#print axioms exactGrade
end DescentReview.Min
