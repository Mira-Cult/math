import ArithmeticCalculus.Derivation

namespace Z3Source

/-! ### 6. Fragment monotonicity: every checked `Z_k` derivation embeds into `Z_{k+1}` -/

theorem NumTm.wf_embedNext {ctx : Ctx} {t : NumTm} (h : t.wf ctx = true) :
    t.wf ctx.embedNext = true := by
  induction t with
  | var i =>
    simp only [NumTm.wf, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨Ctx.embedNext_allows h.1, by rw [Ctx.embedNext_depth h.1]; exact h.2⟩
  | zero => exact Ctx.embedNext_allows h
  | succ t ih => exact ih h
  | add a b iha ihb | mul a b iha ihb =>
    simp only [NumTm.wf, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩

theorem Tm.wf_embedNext {ctx : Ctx} {t : Tm} (h : t.wf ctx = true) :
    t.wf ctx.embedNext = true := by
  cases t with
  | num nt => exact NumTm.wf_embedNext h
  | setVar elem i =>
    simp only [Tm.wf, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨Ctx.embedNext_allows h.1, by rw [Ctx.embedNext_depth h.1]; exact h.2⟩

theorem Tm.has_embedNext {ctx : Ctx} {s : SortTy} {t : Tm} (h : t.has ctx s = true) :
    t.has ctx.embedNext s = true := by
  simp only [Tm.has, Bool.and_eq_true] at h ⊢
  exact ⟨Tm.wf_embedNext h.1, h.2⟩

theorem Fm.wf_embedNext {ctx : Ctx} {f : Fm} (h : f.wf ctx = true) :
    f.wf ctx.embedNext = true := by
  induction f generalizing ctx with
  | bot => rfl
  | eq s x y =>
    simp only [Fm.wf, Bool.and_eq_true] at h ⊢
    exact ⟨⟨Ctx.embedNext_allows h.1.1, Tm.has_embedNext h.1.2⟩, Tm.has_embedNext h.2⟩
  | mem elem x y =>
    simp only [Fm.wf, Bool.and_eq_true] at h ⊢
    exact ⟨⟨Ctx.embedNext_allows h.1.1, Tm.has_embedNext h.1.2⟩, Tm.has_embedNext h.2⟩
  | neg a ih => exact ih h
  | imp a b iha ihb | and a b iha ihb | or a b iha ihb =>
    simp only [Fm.wf, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | all s body ih | ex s body ih =>
    simp only [Fm.wf, Bool.and_eq_true] at h ⊢
    refine ⟨Ctx.embedNext_allows h.1, ?_⟩
    rw [← Ctx.embedNext_push h.1]
    exact ih h.2

theorem Seq.wf_embedNext {ctx : Ctx} {q : Seq} (h : q.wf ctx = true) :
    q.wf ctx.embedNext = true := by
  simp only [Seq.wf, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨fun f hf => Fm.wf_embedNext (h.1 f hf), fun f hf => Fm.wf_embedNext (h.2 f hf)⟩

/-- Monotonicity of finite static sort fragments:
every checked `Z_k` derivation (e.g. `Z₂` at `ctx = [0, 0]`) is literally a checked
`Z_{k+1}` derivation (e.g. `Z₃` at `ctx = [0, 0, 0]`) with the exact same sequent. -/
theorem infer_embedNext {ctx : Ctx} {p : Pf} {q : Seq}
    (h : infer ctx p = some q) : infer ctx.embedNext p = some q := by
  induction p generalizing ctx q with
  | id a =>
    simp only [infer] at h ⊢
    split at h
    · rename_i hw; simp only [Fm.wf_embedNext hw, ↓reduceIte]; exact h
    · cases h
  | botL => exact h
  | wkL a p ih | wkR a p ih | andL1 a p ih | andL2 a p ih | orR1 a p ih | orR2 a p ih =>
    simp only [infer] at h ⊢
    split at h
    · rename_i hw
      simp only [Fm.wf_embedNext hw, ↓reduceIte]
      cases hp : infer ctx p with
      | none => simp [hp] at h
      | some qp => simp only [hp] at h; rw [ih hp]; exact h
    · cases h
  | ctrL p ih | ctrR p ih | unfocusL k p ih | unfocusR k p ih
  | negL p ih | negR p ih | impR p ih =>
    simp only [infer] at h ⊢
    cases hp : infer ctx p with
    | none => simp [hp] at h
    | some qp => simp only [hp] at h; rw [ih hp]; exact h
  | cut a pL pR ihL ihR =>
    simp only [infer] at h ⊢
    split at h
    · rename_i hw
      simp only [Fm.wf_embedNext hw, ↓reduceIte]
      cases hL : infer ctx pL with
      | none => simp [hL] at h
      | some qL =>
        cases hR : infer ctx pR with
        | none => simp [hL, hR] at h
        | some qR =>
          simp only [hL, hR] at h
          rw [ihL hL, ihR hR]; exact h
    · cases h
  | impL p1 p2 ih1 ih2 | andR p1 p2 ih1 ih2 | orL p1 p2 ih1 ih2 =>
    simp only [infer] at h ⊢
    cases h1 : infer ctx p1 with
    | none => simp [h1] at h
    | some q1 =>
      cases h2 : infer ctx p2 with
      | none => simp [h1, h2] at h
      | some q2 =>
        simp only [h1, h2] at h
        rw [ih1 h1, ih2 h2]; exact h
  | allL s body w p ih | exR s body w p ih =>
    simp only [infer] at h ⊢
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      have hall := Ctx.embedNext_allows hcond.1.1
      have hbw : body.wf (ctx.embedNext.push s) = true := by
        rw [← Ctx.embedNext_push hcond.1.1]; exact Fm.wf_embedNext hcond.1.2
      have hww := Tm.has_embedNext hcond.2
      simp only [hall, hbw, hww, Bool.and_self, ↓reduceIte]
      cases hp : infer ctx p with
      | none => simp [hp] at h
      | some qp => simp only [hp] at h; rw [ih hp]; exact h
    · cases h
  | allR s body side p ih | exL s body side p ih =>
    simp only [infer] at h ⊢
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      have hall := Ctx.embedNext_allows hcond.1.1
      have hbw : body.wf (ctx.embedNext.push s) = true := by
        rw [← Ctx.embedNext_push hcond.1.1]; exact Fm.wf_embedNext hcond.1.2
      have hsw := Seq.wf_embedNext hcond.2
      simp only [hall, hbw, hsw, Bool.and_self, ↓reduceIte]
      rw [← Ctx.embedNext_push hcond.1.1]
      cases hp : infer (ctx.push s) p with
      | none => simp [hp] at h
      | some qp => simp only [hp] at h; rw [ih hp]; exact h
    · cases h
  | comp elem phi =>
    simp only [infer] at h ⊢
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      have hall := Ctx.embedNext_allows hcond.1
      have helem : ctx.allows elem = true := by
        have h1 : elem.level + 1 < ctx.length := of_decide_eq_true hcond.1
        exact decide_eq_true (Nat.lt_of_succ_lt h1)
      have hpw : phi.wf (ctx.embedNext.push elem) = true := by
        rw [← Ctx.embedNext_push helem]; exact Fm.wf_embedNext hcond.2
      simp only [hall, hpw, Bool.and_self, ↓reduceIte]; exact h
    · cases h
  | ext elem =>
    simp only [infer] at h ⊢
    split at h
    · rename_i hcond; simp only [Ctx.embedNext_allows hcond, ↓reduceIte]; exact h
    · cases h
  | ind phi =>
    simp only [infer] at h ⊢
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      have hall := Ctx.embedNext_allows hcond.1
      have hpw : phi.wf (ctx.embedNext.push .nat) = true := by
        rw [← Ctx.embedNext_push hcond.1]; exact Fm.wf_embedNext hcond.2
      simp only [hall, hpw, Bool.and_self, ↓reduceIte]; exact h
    · cases h
  | eqRefl s t =>
    simp only [infer] at h ⊢
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      simp only [Ctx.embedNext_allows hcond.1, Tm.has_embedNext hcond.2, Bool.and_self, ↓reduceIte]
      exact h
    · cases h
  | eqSubst s t1 t2 phi =>
    simp only [infer] at h ⊢
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      have hall := Ctx.embedNext_allows hcond.1.1.1
      have hpw : phi.wf (ctx.embedNext.push s) = true := by
        rw [← Ctx.embedNext_push hcond.1.1.1]; exact Fm.wf_embedNext hcond.2
      simp only [hall, Tm.has_embedNext hcond.1.1.2, Tm.has_embedNext hcond.1.2, hpw,
        Bool.and_self, ↓reduceIte]
      exact h
    · cases h
  | pa ax =>
    simp only [infer] at h ⊢
    split at h
    · rename_i hcond; simp only [Ctx.embedNext_allows hcond, ↓reduceIte]; exact h
    · cases h

/-! ### 7. Smoke tests verifying static sort isolation (`Z₂` rejects classes, `Z₃` admits impredicative classes) -/

section SmokeTests

/-- Impredicative class comprehension `∃ C : Class. ∀ X : Real. X ∈ C ↔ ∀ D : Class. X ∈ D → X ∈ D`
is accepted in `Z₃` (`[0, 0, 0]`) and rejected in `Z₂` (`[0, 0]`). -/
private def impredClassPhi : Fm :=
  .all .cls (.imp (.memR 0 0) (.memR 0 0))

theorem z3_accepts_impredicative_class_comp :
    (infer Ctx.z3 (.comp .real impredClassPhi)).isSome = true := by
  decide

theorem z2_rejects_class_comp :
    infer Ctx.z2 (.comp .real impredClassPhi) = none := by
  decide

/-- Real comprehension `∃ X : Real. ∀ n : Nat. n ∈ X ↔ n = 0` checks in `Z₂` and embeds into `Z₃`. -/
private def zeroRealPhi : Fm := .eqN (.var 0) .zero

theorem z2_accepts_real_comp :
    infer Ctx.z2 (.comp .nat zeroRealPhi) = some ⟨[], [compFormula .nat zeroRealPhi]⟩ := by
  decide

theorem z2_real_comp_embeds_in_z3 :
    infer Ctx.z3 (.comp .nat zeroRealPhi) = some ⟨[], [compFormula .nat zeroRealPhi]⟩ :=
  infer_embedNext z2_accepts_real_comp

/-- Eigen-variable escape check: trying to return the bound real outside `exL` is rejected. -/
theorem exL_rejects_escape :
    infer Ctx.z3 (.exL .real (.memN .zero 0) ⟨[], [.memN .zero 0]⟩ (.id (.memN .zero 0))) = none := by
  decide

end SmokeTests

end Z3Source
