import L2Logic.CodedOmega
import L2Logic.Substitution
import PALogic.FormulaSemantics

/-! Generic second-order semantics over a specified set carrier, with
number assignments shared with the ordinary PA language. The
capture-avoiding substitution arguments of the existing full-model
semantics are parameterized by the carrier. This works on actual coded
rosters without asserting that all subsets of the numbers are present. -/
set_option autoImplicit false
namespace L2Logic
open PALogic.Spec PALogic.Spec.PA
namespace L2
abbrev IndexEnv (U : Type) := Nat → U

def IndexEnv.update {U : Type} (senv : IndexEnv U) (X : Nat) (S : U) : IndexEnv U :=
  fun Y => if Y=X then S else senv Y

def Form.holdsIndexed {U : Type} (M : U→Nat→Prop) (env0 : Env) (env1 : IndexEnv U) : Form → Prop
  | .eq t u => t.eval env0=u.eval env0
  | .lt t u => t.eval env0<u.eval env0
  | .mem t X => M (env1 X) (t.eval env0)
  | .imp p q => p.holdsIndexed M env0 env1 → q.holdsIndexed M env0 env1
  | .neg p => ¬p.holdsIndexed M env0 env1
  | .all0 x p => ∀ v : Nat, p.holdsIndexed M (env0.update x v) env1
  | .all1 X p => ∀ i : U, p.holdsIndexed M env0 (env1.update X i)
end L2
open PALogic PALogic.Spec PALogic.Spec.PA PALogic.PATrace PALogic.PAControls L2
namespace Indexed
variable {U : Type} (M : U→Nat→Prop)
theorem setEnv_update_idem (senv : IndexEnv U) (X : Nat) (S T : U) :
    (senv.update X S).update X T = senv.update X T := by
  funext Y
  by_cases hY : Y = X <;> simp [IndexEnv.update, hY]

theorem setEnv_update_comm (senv : IndexEnv U) {X Y : Nat} (hXY : X ≠ Y) (S T : U) :
    (senv.update X S).update Y T = (senv.update Y T).update X S := by
  funext Z
  by_cases hX : Z = X
  · subst hX
    simp [IndexEnv.update, hXY]
  · by_cases hY : Z = Y
    · subst hY
      simp [IndexEnv.update, hXY.symm]
    · simp [IndexEnv.update, hX, hY]

theorem holds_update0_of_not_mem (p : L2.Form) (x v : Nat)
    (hx : x ∉ p.freeNumVars) :
    ∀ (env0 : Env) (env1 : IndexEnv U), p.holdsIndexed M (env0.update x v) env1 ↔ p.holdsIndexed M env0 env1 := by
  induction p with
  | eq t u =>
    intro env0 env1
    simp only [L2.Form.freeNumVars, List.mem_append, not_or] at hx
    simp [L2.Form.holdsIndexed, eval_update_of_not_mem env0 t x v hx.1,
          eval_update_of_not_mem env0 u x v hx.2]
  | lt t u =>
    intro env0 env1
    simp only [L2.Form.freeNumVars, List.mem_append, not_or] at hx
    simp [L2.Form.holdsIndexed, eval_update_of_not_mem env0 t x v hx.1,
          eval_update_of_not_mem env0 u x v hx.2]
  | mem t X =>
    intro env0 env1
    simp only [L2.Form.freeNumVars] at hx
    simp [L2.Form.holdsIndexed, eval_update_of_not_mem env0 t x v hx]
  | imp p q ihp ihq =>
    intro env0 env1
    simp only [L2.Form.freeNumVars, List.mem_append, not_or] at hx
    change (p.holdsIndexed M (env0.update x v) env1 → q.holdsIndexed M (env0.update x v) env1) ↔
           (p.holdsIndexed M env0 env1 → q.holdsIndexed M env0 env1)
    rw [ihp hx.1 env0 env1, ihq hx.2 env0 env1]
  | neg p ih =>
    intro env0 env1
    simp only [L2.Form.freeNumVars] at hx
    change (¬ p.holdsIndexed M (env0.update x v) env1) ↔ (¬ p.holdsIndexed M env0 env1)
    rw [ih hx env0 env1]
  | all0 y p ih =>
    intro env0 env1
    change (∀ w : Nat, p.holdsIndexed M ((env0.update x v).update y w) env1) ↔
           (∀ w : Nat, p.holdsIndexed M (env0.update y w) env1)
    by_cases hyx : y = x
    · subst hyx
      simp only [env_update_idem]
    · have hx' : x ∉ p.freeNumVars := by
        intro hmem
        apply hx
        simp [L2.Form.freeNumVars, List.mem_filter, hmem, bne_iff_ne, Ne.symm hyx]
      constructor
      · intro h w
        have hw := h w
        rw [env_update_comm env0 (Ne.symm hyx) v w] at hw
        exact (ih hx' (env0.update y w) env1).mp hw
      · intro h w
        rw [env_update_comm env0 (Ne.symm hyx) v w]
        exact (ih hx' (env0.update y w) env1).mpr (h w)
  | all1 X p ih =>
    intro env0 env1
    simp only [L2.Form.freeNumVars] at hx
    change (∀ S : U, p.holdsIndexed M (env0.update x v) (env1.update X S)) ↔
           (∀ S : U, p.holdsIndexed M env0 (env1.update X S))
    constructor
    · intro h S
      exact (ih hx env0 (env1.update X S)).mp (h S)
    · intro h S
      exact (ih hx env0 (env1.update X S)).mpr (h S)

theorem holds_update1_of_not_mem (p : L2.Form) (X : Nat) (S : U)
    (hX : X ∉ p.freeSetVars) :
    ∀ (env0 : Env) (env1 : IndexEnv U), p.holdsIndexed M env0 (env1.update X S) ↔ p.holdsIndexed M env0 env1 := by
  induction p with
  | eq t u =>
    intro _ _; exact Iff.rfl
  | lt t u =>
    intro _ _; exact Iff.rfl
  | mem t Y =>
    intro env0 env1
    have hne : Y ≠ X := by
      intro h; apply hX; subst h; simp [L2.Form.freeSetVars]
    simp [L2.Form.holdsIndexed, IndexEnv.update, hne]
  | imp p q ihp ihq =>
    intro env0 env1
    simp only [L2.Form.freeSetVars, List.mem_append, not_or] at hX
    change (p.holdsIndexed M env0 (env1.update X S) → q.holdsIndexed M env0 (env1.update X S)) ↔
           (p.holdsIndexed M env0 env1 → q.holdsIndexed M env0 env1)
    rw [ihp hX.1 env0 env1, ihq hX.2 env0 env1]
  | neg p ih =>
    intro env0 env1
    simp only [L2.Form.freeSetVars] at hX
    change (¬ p.holdsIndexed M env0 (env1.update X S)) ↔ (¬ p.holdsIndexed M env0 env1)
    rw [ih hX env0 env1]
  | all0 x p ih =>
    intro env0 env1
    simp only [L2.Form.freeSetVars] at hX
    change (∀ w : Nat, p.holdsIndexed M (env0.update x w) (env1.update X S)) ↔
           (∀ w : Nat, p.holdsIndexed M (env0.update x w) env1)
    constructor
    · intro h w
      exact (ih hX (env0.update x w) env1).mp (h w)
    · intro h w
      exact (ih hX (env0.update x w) env1).mpr (h w)
  | all1 Y p ih =>
    intro env0 env1
    change (∀ T : U, p.holdsIndexed M env0 ((env1.update X S).update Y T)) ↔
           (∀ T : U, p.holdsIndexed M env0 (env1.update Y T))
    by_cases hYX : Y = X
    · subst hYX
      simp only [setEnv_update_idem]
    · have hX' : X ∉ p.freeSetVars := by
        intro hmem
        apply hX
        simp [L2.Form.freeSetVars, List.mem_filter, hmem, bne_iff_ne, Ne.symm hYX]
      constructor
      · intro h T
        have hT := h T
        rw [setEnv_update_comm env1 (Ne.symm hYX) S T] at hT
        exact (ih hX' env0 (env1.update Y T)).mp hT
      · intro h T
        rw [setEnv_update_comm env1 (Ne.symm hYX) S T]
        exact (ih hX' env0 (env1.update Y T)).mpr (h T)

theorem holds_subst0 (p : L2.Form) (x : Nat) (s : Term) (hs : L2.SafeSubst0 x s p) :
    ∀ (env0 : Env) (env1 : IndexEnv U),
      (p.subst0 x s).holdsIndexed M env0 env1 ↔ p.holdsIndexed M (env0.update x (s.eval env0)) env1 := by
  induction p with
  | eq t u =>
    intro env0 env1
    simp [L2.Form.subst0, L2.Form.holdsIndexed, eval_subst]
  | lt t u =>
    intro env0 env1
    simp [L2.Form.subst0, L2.Form.holdsIndexed, eval_subst]
  | mem t X =>
    intro env0 env1
    simp [L2.Form.subst0, L2.Form.holdsIndexed, eval_subst]
  | imp p q ihp ihq =>
    intro env0 env1
    obtain ⟨hsp, hsq⟩ := hs
    change ((p.subst0 x s).holdsIndexed M env0 env1 → (q.subst0 x s).holdsIndexed M env0 env1) ↔
           (p.holdsIndexed M (env0.update x (s.eval env0)) env1 → q.holdsIndexed M (env0.update x (s.eval env0)) env1)
    rw [ihp hsp env0 env1, ihq hsq env0 env1]
  | neg p ih =>
    intro env0 env1
    change (¬ (p.subst0 x s).holdsIndexed M env0 env1) ↔ (¬ p.holdsIndexed M (env0.update x (s.eval env0)) env1)
    rw [ih hs env0 env1]
  | all0 y p ih =>
    intro env0 env1
    by_cases hyx : y = x
    · subst hyx
      simp only [L2.Form.subst0, ite_true]
      change (∀ w : Nat, p.holdsIndexed M (env0.update y w) env1) ↔
             (∀ w : Nat, p.holdsIndexed M ((env0.update y (s.eval env0)).update y w) env1)
      simp only [env_update_idem]
    · rcases hs with heq | ⟨hynot, hsp⟩
      · exact False.elim (hyx heq)
      · simp only [L2.Form.subst0, ite_eq_right hyx]
        change (∀ w : Nat, (p.subst0 x s).holdsIndexed M (env0.update y w) env1) ↔
               (∀ w : Nat, p.holdsIndexed M ((env0.update x (s.eval env0)).update y w) env1)
        constructor
        · intro h w
          have hw := (ih hsp (env0.update y w) env1).mp (h w)
          rw [eval_update_of_not_mem env0 s y w hynot,
              env_update_comm env0 hyx w (s.eval env0)] at hw
          exact hw
        · intro h w
          apply (ih hsp (env0.update y w) env1).mpr
          rw [eval_update_of_not_mem env0 s y w hynot,
              env_update_comm env0 hyx w (s.eval env0)]
          exact h w
  | all1 X p ih =>
    intro env0 env1
    change (∀ S : U, (p.subst0 x s).holdsIndexed M env0 (env1.update X S)) ↔
           (∀ S : U, p.holdsIndexed M (env0.update x (s.eval env0)) (env1.update X S))
    constructor
    · intro h S
      exact (ih hs env0 (env1.update X S)).mp (h S)
    · intro h S
      exact (ih hs env0 (env1.update X S)).mpr (h S)

theorem holds_subst1 (p : L2.Form) (X Y : Nat) (hs : L2.SafeSubst1 X Y p) :
    ∀ (env0 : Env) (env1 : IndexEnv U),
      (p.subst1 X Y).holdsIndexed M env0 env1 ↔ p.holdsIndexed M env0 (env1.update X (env1 Y)) := by
  induction p with
  | eq t u =>
    intro _ _; exact Iff.rfl
  | lt t u =>
    intro _ _; exact Iff.rfl
  | mem t Z =>
    intro env0 env1
    by_cases hZX : Z = X
    · subst hZX
      simp [L2.Form.subst1, L2.Form.holdsIndexed, IndexEnv.update]
    · simp [L2.Form.subst1, L2.Form.holdsIndexed, IndexEnv.update, hZX]
  | imp p q ihp ihq =>
    intro env0 env1
    obtain ⟨hsp, hsq⟩ := hs
    change ((p.subst1 X Y).holdsIndexed M env0 env1 → (q.subst1 X Y).holdsIndexed M env0 env1) ↔
           (p.holdsIndexed M env0 (env1.update X (env1 Y)) → q.holdsIndexed M env0 (env1.update X (env1 Y)))
    rw [ihp hsp env0 env1, ihq hsq env0 env1]
  | neg p ih =>
    intro env0 env1
    change (¬ (p.subst1 X Y).holdsIndexed M env0 env1) ↔ (¬ p.holdsIndexed M env0 (env1.update X (env1 Y)))
    rw [ih hs env0 env1]
  | all0 x p ih =>
    intro env0 env1
    change (∀ w : Nat, (p.subst1 X Y).holdsIndexed M (env0.update x w) env1) ↔
           (∀ w : Nat, p.holdsIndexed M (env0.update x w) (env1.update X (env1 Y)))
    constructor
    · intro h w
      exact (ih hs (env0.update x w) env1).mp (h w)
    · intro h w
      exact (ih hs (env0.update x w) env1).mpr (h w)
  | all1 Z p ih =>
    intro env0 env1
    by_cases hZX : Z = X
    · subst hZX
      simp only [L2.Form.subst1, ite_true]
      change (∀ S : U, p.holdsIndexed M env0 (env1.update Z S)) ↔
             (∀ S : U, p.holdsIndexed M env0 ((env1.update Z (env1 Y)).update Z S))
      simp only [setEnv_update_idem]
    · rcases hs with heq | ⟨hZY, hsp⟩
      · exact False.elim (hZX heq)
      · simp only [L2.Form.subst1, ite_eq_right hZX]
        change (∀ S : U, (p.subst1 X Y).holdsIndexed M env0 (env1.update Z S)) ↔
               (∀ S : U, p.holdsIndexed M env0 ((env1.update X (env1 Y)).update Z S))
        constructor
        · intro h S
          have hS := (ih hsp env0 (env1.update Z S)).mp (h S)
          have hY : (env1.update Z S) Y = env1 Y := by simp [IndexEnv.update, Ne.symm hZY]
          rw [hY, setEnv_update_comm env1 hZX S (env1 Y)] at hS
          exact hS
        · intro h S
          apply (ih hsp env0 (env1.update Z S)).mpr
          have hY : (env1.update Z S) Y = env1 Y := by simp [IndexEnv.update, Ne.symm hZY]
          rw [hY, setEnv_update_comm env1 hZX S (env1 Y)]
          exact h S

theorem l2_or_holds (env0 : Env) (env1 : IndexEnv U) (p q : L2.Form) :
    (L2.Form.or p q).holdsIndexed M env0 env1 ↔ (p.holdsIndexed M env0 env1 ∨ q.holdsIndexed M env0 env1) := by
  change (¬ p.holdsIndexed M env0 env1 → q.holdsIndexed M env0 env1) ↔ (p.holdsIndexed M env0 env1 ∨ q.holdsIndexed M env0 env1)
  constructor
  · intro h
    by_cases hp : p.holdsIndexed M env0 env1
    · exact .inl hp
    · exact .inr (h hp)
  · intro h hnp
    rcases h with hp | hq
    · exact False.elim (hnp hp)
    · exact hq

theorem l2_and_holds (env0 : Env) (env1 : IndexEnv U) (p q : L2.Form) :
    (L2.Form.and p q).holdsIndexed M env0 env1 ↔ (p.holdsIndexed M env0 env1 ∧ q.holdsIndexed M env0 env1) := by
  change ¬ (p.holdsIndexed M env0 env1 → ¬ q.holdsIndexed M env0 env1) ↔ (p.holdsIndexed M env0 env1 ∧ q.holdsIndexed M env0 env1)
  constructor
  · intro h
    by_cases hp : p.holdsIndexed M env0 env1
    · by_cases hq : q.holdsIndexed M env0 env1
      · exact ⟨hp, hq⟩
      · exact False.elim (h (fun _ => hq))
    · exact False.elim (h (fun hp' => False.elim (hp hp')))
  · rintro ⟨hp, hq⟩ himp
    exact himp hp hq

theorem l2_iff_holds (env0 : Env) (env1 : IndexEnv U) (p q : L2.Form) :
    (L2.Form.iff p q).holdsIndexed M env0 env1 ↔ (p.holdsIndexed M env0 env1 ↔ q.holdsIndexed M env0 env1) := by
  unfold L2.Form.iff
  rw [l2_and_holds]
  change (p.holdsIndexed M env0 env1 → q.holdsIndexed M env0 env1) ∧ (q.holdsIndexed M env0 env1 → p.holdsIndexed M env0 env1) ↔ _
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

theorem l2_ex1_holds (env0 : Env) (env1 : IndexEnv U) (X : Nat) (p : L2.Form) :
    (L2.Form.ex1 X p).holdsIndexed M env0 env1 ↔ ∃ S : U, p.holdsIndexed M env0 (env1.update X S) := by
  change ¬ (∀ S : U, ¬ p.holdsIndexed M env0 (env1.update X S)) ↔
         ∃ S : U, p.holdsIndexed M env0 (env1.update X S)
  constructor
  · intro h
    exact Classical.byContradiction fun hnex => h (fun S hp => hnex ⟨S, hp⟩)
  · rintro ⟨S, hp⟩ hall
    exact hall S hp



theorem codedEquivalent (R : CodedOmega.Real) (p : L2.Form) : ∀ a b,
    CodedOmega.holds R a b p ↔ p.holdsIndexed (CodedOmega.member R) (CodedOmega.lookup a) (CodedOmega.lookup b) := by
  induction p with
  | eq t u => intros; rfl
  | lt t u => intros; rfl
  | mem t X => intros; rfl
  | imp p q ih jh => intro a b; simp only [CodedOmega.holds,L2.Form.holdsIndexed,ih,jh]
  | neg p ih => intro a b; simp only [CodedOmega.holds,L2.Form.holdsIndexed,ih]
  | all0 x p ih =>
    intro a b
    exact forall_congr' fun v => ih ((x,v)::a) b
  | all1 X p ih =>
    intro a b
    exact forall_congr' fun i => ih a ((X,i)::b)

#print axioms holds_subst0
#print axioms holds_subst1
#print axioms codedEquivalent
end Indexed
end L2Logic
