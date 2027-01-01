import ArithmeticHenkin.DefinableSets
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace L2Logic.ACA0.DefinableSets
open L2Logic.L2
open PALogic.Spec.PA (Term)
universe u
variable {M : Type u} (A : Arithmetic M) {P Q : M→Prop}
abbrev NEnv (M : Type u) := Nat→M
abbrev SEnv (A : Arithmetic M) (P Q : M→Prop) := Nat→DSet A P Q
theorem upd_idem {C : Type u} (a : Nat→C) (i : Nat) (v w : C) :
    upd (upd a i v) i w=upd a i w := by
  funext j;by_cases h:j=i <;> simp [upd,h]
theorem upd_comm {C : Type u} (a : Nat→C) {i j : Nat} (h:i≠j) (v w : C) :
    upd (upd a i v) j w=upd (upd a j w) i v := by
  funext k;by_cases e:k=i <;> by_cases f:k=j <;> simp_all [upd]
theorem eval_update_of_not_mem (env : Nat→M) (t : Term) (x : Nat) (v : M)
    (hx:x∉t.vars) : termEval A (upd env x v) t=termEval A env t := by
  induction t with
  | var i => have h:i≠x:=fun e=>hx (by subst i;simp [Term.vars]);simp [termEval,upd,h]
  | zero=>rfl
  | succ t ih=>simp only [Term.vars] at hx;simp [termEval,ih hx]
  | add t u ih jh | mul t u ih jh =>
    simp only [Term.vars,List.mem_append,not_or] at hx
    simp [termEval,ih hx.1,jh hx.2]
theorem eval_subst (env : Nat→M) (t : Term) (x : Nat) (s : Term) :
    termEval A env (t.subst x s)=termEval A (upd env x (termEval A env s)) t := by
  induction t with
  | var i=>by_cases h:i=x <;> simp [Term.subst,termEval,upd,h]
  | zero=>rfl
  | succ t ih=>simp [Term.subst,termEval,ih]
  | add t u ih jh | mul t u ih jh=>simp [Term.subst,termEval,ih,jh]
theorem holds_update0_of_not_mem (p : L2.Form) (x : Nat) (v : M)
    (hx : x ∉ p.freeNumVars) :
    ∀ (env0 : NEnv M) (env1 : SEnv A P Q), holds A p (upd env0 x v) env1 ↔ holds A p env0 env1 := by
  induction p with
  | eq t u =>
    intro env0 env1
    simp only [L2.Form.freeNumVars, List.mem_append, not_or] at hx
    simp [holds, eval_update_of_not_mem A env0 t x v hx.1,
          eval_update_of_not_mem A env0 u x v hx.2]
  | lt t u =>
    intro env0 env1
    simp only [L2.Form.freeNumVars, List.mem_append, not_or] at hx
    simp [holds, eval_update_of_not_mem A env0 t x v hx.1,
          eval_update_of_not_mem A env0 u x v hx.2]
  | mem t X =>
    intro env0 env1
    simp only [L2.Form.freeNumVars] at hx
    simp [holds, eval_update_of_not_mem A env0 t x v hx]
  | imp p q ihp ihq =>
    intro env0 env1
    simp only [L2.Form.freeNumVars, List.mem_append, not_or] at hx
    change (holds A p (upd env0 x v) env1 → holds A q (upd env0 x v) env1) ↔
           (holds A p env0 env1 → holds A q env0 env1)
    rw [ihp hx.1 env0 env1, ihq hx.2 env0 env1]
  | neg p ih =>
    intro env0 env1
    simp only [L2.Form.freeNumVars] at hx
    change (¬ holds A p (upd env0 x v) env1) ↔ (¬ holds A p env0 env1)
    rw [ih hx env0 env1]
  | all0 y p ih =>
    intro env0 env1
    change (∀ w : M, holds A p (upd (upd env0 x v) y w) env1) ↔
           (∀ w : M, holds A p (upd env0 y w) env1)
    by_cases hyx : y = x
    · subst hyx
      simp only [upd_idem]
    · have hx' : x ∉ p.freeNumVars := by
        intro hmem
        apply hx
        simp [L2.Form.freeNumVars, List.mem_filter, hmem, bne_iff_ne, Ne.symm hyx]
      constructor
      · intro h w
        have hw := h w
        rw [upd_comm env0 (Ne.symm hyx) v w] at hw
        exact (ih hx' (upd env0 y w) env1).mp hw
      · intro h w
        rw [upd_comm env0 (Ne.symm hyx) v w]
        exact (ih hx' (upd env0 y w) env1).mpr (h w)
  | all1 X p ih =>
    intro env0 env1
    simp only [L2.Form.freeNumVars] at hx
    change (∀ S : DSet A P Q, holds A p (upd env0 x v) (upd env1 X S)) ↔
           (∀ S : DSet A P Q, holds A p env0 (upd env1 X S))
    constructor
    · intro h S
      exact (ih hx env0 (upd env1 X S)).mp (h S)
    · intro h S
      exact (ih hx env0 (upd env1 X S)).mpr (h S)

theorem holds_update1_of_not_mem (p : L2.Form) (X : Nat) (S : DSet A P Q)
    (hX : X ∉ p.freeSetVars) :
    ∀ (env0 : NEnv M) (env1 : SEnv A P Q), holds A p env0 (upd env1 X S) ↔ holds A p env0 env1 := by
  induction p with
  | eq t u =>
    intro _ _; exact Iff.rfl
  | lt t u =>
    intro _ _; exact Iff.rfl
  | mem t Y =>
    intro env0 env1
    have hne : Y ≠ X := by
      intro h; apply hX; subst h; simp [L2.Form.freeSetVars]
    simp [holds, upd, hne]
  | imp p q ihp ihq =>
    intro env0 env1
    simp only [L2.Form.freeSetVars, List.mem_append, not_or] at hX
    change (holds A p env0 (upd env1 X S) → holds A q env0 (upd env1 X S)) ↔
           (holds A p env0 env1 → holds A q env0 env1)
    rw [ihp hX.1 env0 env1, ihq hX.2 env0 env1]
  | neg p ih =>
    intro env0 env1
    simp only [L2.Form.freeSetVars] at hX
    change (¬ holds A p env0 (upd env1 X S)) ↔ (¬ holds A p env0 env1)
    rw [ih hX env0 env1]
  | all0 x p ih =>
    intro env0 env1
    simp only [L2.Form.freeSetVars] at hX
    change (∀ w : M, holds A p (upd env0 x w) (upd env1 X S)) ↔
           (∀ w : M, holds A p (upd env0 x w) env1)
    constructor
    · intro h w
      exact (ih hX (upd env0 x w) env1).mp (h w)
    · intro h w
      exact (ih hX (upd env0 x w) env1).mpr (h w)
  | all1 Y p ih =>
    intro env0 env1
    change (∀ T : DSet A P Q, holds A p env0 (upd (upd env1 X S) Y T)) ↔
           (∀ T : DSet A P Q, holds A p env0 (upd env1 Y T))
    by_cases hYX : Y = X
    · subst hYX
      simp only [upd_idem]
    · have hX' : X ∉ p.freeSetVars := by
        intro hmem
        apply hX
        simp [L2.Form.freeSetVars, List.mem_filter, hmem, bne_iff_ne, Ne.symm hYX]
      constructor
      · intro h T
        have hT := h T
        rw [upd_comm env1 (Ne.symm hYX) S T] at hT
        exact (ih hX' env0 (upd env1 Y T)).mp hT
      · intro h T
        rw [upd_comm env1 (Ne.symm hYX) S T]
        exact (ih hX' env0 (upd env1 Y T)).mpr (h T)

theorem holds_subst0 (p : L2.Form) (x : Nat) (s : Term) (hs : L2.SafeSubst0 x s p) :
    ∀ (env0 : NEnv M) (env1 : SEnv A P Q),
      holds A (p.subst0 x s) env0 env1 ↔ holds A p (upd env0 x (termEval A env0 s)) env1 := by
  induction p with
  | eq t u =>
    intro env0 env1
    simp [L2.Form.subst0, holds, eval_subst A]
  | lt t u =>
    intro env0 env1
    simp [L2.Form.subst0, holds, eval_subst A]
  | mem t X =>
    intro env0 env1
    simp [L2.Form.subst0, holds, eval_subst A]
  | imp p q ihp ihq =>
    intro env0 env1
    obtain ⟨hsp, hsq⟩ := hs
    change (holds A (p.subst0 x s) env0 env1 → holds A (q.subst0 x s) env0 env1) ↔
           (holds A p (upd env0 x (termEval A env0 s)) env1 → holds A q (upd env0 x (termEval A env0 s)) env1)
    rw [ihp hsp env0 env1, ihq hsq env0 env1]
  | neg p ih =>
    intro env0 env1
    change (¬ holds A (p.subst0 x s) env0 env1) ↔ (¬ holds A p (upd env0 x (termEval A env0 s)) env1)
    rw [ih hs env0 env1]
  | all0 y p ih =>
    intro env0 env1
    by_cases hyx : y = x
    · subst hyx
      simp only [L2.Form.subst0, ite_true]
      change (∀ w : M, holds A p (upd env0 y w) env1) ↔
             (∀ w : M, holds A p (upd (upd env0 y (termEval A env0 s)) y w) env1)
      simp only [upd_idem]
    · rcases hs with heq | ⟨hynot, hsp⟩
      · exact False.elim (hyx heq)
      · simp only [L2.Form.subst0, ite_eq_right hyx]
        change (∀ w : M, holds A (p.subst0 x s) (upd env0 y w) env1) ↔
               (∀ w : M, holds A p (upd (upd env0 x (termEval A env0 s)) y w) env1)
        constructor
        · intro h w
          have hw := (ih hsp (upd env0 y w) env1).mp (h w)
          rw [eval_update_of_not_mem A env0 s y w hynot,
              upd_comm env0 hyx w (termEval A env0 s)] at hw
          exact hw
        · intro h w
          apply (ih hsp (upd env0 y w) env1).mpr
          rw [eval_update_of_not_mem A env0 s y w hynot,
              upd_comm env0 hyx w (termEval A env0 s)]
          exact h w
  | all1 X p ih =>
    intro env0 env1
    change (∀ S : DSet A P Q, holds A (p.subst0 x s) env0 (upd env1 X S)) ↔
           (∀ S : DSet A P Q, holds A p (upd env0 x (termEval A env0 s)) (upd env1 X S))
    constructor
    · intro h S
      exact (ih hs env0 (upd env1 X S)).mp (h S)
    · intro h S
      exact (ih hs env0 (upd env1 X S)).mpr (h S)

theorem holds_subst1 (p : L2.Form) (X Y : Nat) (hs : L2.SafeSubst1 X Y p) :
    ∀ (env0 : NEnv M) (env1 : SEnv A P Q),
      holds A (p.subst1 X Y) env0 env1 ↔ holds A p env0 (upd env1 X (env1 Y)) := by
  induction p with
  | eq t u =>
    intro _ _; exact Iff.rfl
  | lt t u =>
    intro _ _; exact Iff.rfl
  | mem t Z =>
    intro env0 env1
    by_cases hZX : Z = X
    · subst hZX
      simp [L2.Form.subst1, holds, upd]
    · simp [L2.Form.subst1, holds, upd, hZX]
  | imp p q ihp ihq =>
    intro env0 env1
    obtain ⟨hsp, hsq⟩ := hs
    change (holds A (p.subst1 X Y) env0 env1 → holds A (q.subst1 X Y) env0 env1) ↔
           (holds A p env0 (upd env1 X (env1 Y)) → holds A q env0 (upd env1 X (env1 Y)))
    rw [ihp hsp env0 env1, ihq hsq env0 env1]
  | neg p ih =>
    intro env0 env1
    change (¬ holds A (p.subst1 X Y) env0 env1) ↔ (¬ holds A p env0 (upd env1 X (env1 Y)))
    rw [ih hs env0 env1]
  | all0 x p ih =>
    intro env0 env1
    change (∀ w : M, holds A (p.subst1 X Y) (upd env0 x w) env1) ↔
           (∀ w : M, holds A p (upd env0 x w) (upd env1 X (env1 Y)))
    constructor
    · intro h w
      exact (ih hs (upd env0 x w) env1).mp (h w)
    · intro h w
      exact (ih hs (upd env0 x w) env1).mpr (h w)
  | all1 Z p ih =>
    intro env0 env1
    by_cases hZX : Z = X
    · subst hZX
      simp only [L2.Form.subst1, ite_true]
      change (∀ S : DSet A P Q, holds A p env0 (upd env1 Z S)) ↔
             (∀ S : DSet A P Q, holds A p env0 (upd (upd env1 Z (env1 Y)) Z S))
      simp only [upd_idem]
    · rcases hs with heq | ⟨hZY, hsp⟩
      · exact False.elim (hZX heq)
      · simp only [L2.Form.subst1, ite_eq_right hZX]
        change (∀ S : DSet A P Q, holds A (p.subst1 X Y) env0 (upd env1 Z S)) ↔
               (∀ S : DSet A P Q, holds A p env0 (upd (upd env1 X (env1 Y)) Z S))
        constructor
        · intro h S
          have hS := (ih hsp env0 (upd env1 Z S)).mp (h S)
          have hY : (upd env1 Z S) Y = env1 Y := by simp [upd, Ne.symm hZY]
          rw [hY, upd_comm env1 hZX S (env1 Y)] at hS
          exact hS
        · intro h S
          apply (ih hsp env0 (upd env1 Z S)).mpr
          have hY : (upd env1 Z S) Y = env1 Y := by simp [upd, Ne.symm hZY]
          rw [hY, upd_comm env1 hZX S (env1 Y)]
          exact h S


#print axioms holds_subst0
#print axioms holds_subst1
end L2Logic.ACA0.DefinableSets
