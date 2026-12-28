import GradedClocks.Internal.ApertureTierCoat

/-! At specialization grades up to 2, explicit normalized results make the
hereditary request ceiling linear. This is not a least-guard assertion. -/
namespace Aperture.Tier.Scan.Small

variable {j c d k f H : Nat} {u v a : Ty} {r : Rename}

def occurs (j : Nat) : Nat → Ty → Prop
  | _, .ground => False
  | c, .var i => j = 0 ∧ c = i
  | c, .arr u v => occurs j c u ∨ occurs j c v
  | c, .all k u => occurs j (raised j c k) u
  | c, .app k f u => (j = k+1 ∧ c = f) ∨ occurs j (localCut j c k) u

def Keeps (r : Rename) (j c d : Nat) := ∀ i, d = r j i ↔ c = i

theorem Keeps.lifted (h : Keeps r j c d) (k : Nat) :
    Keeps (lift r k) j (raised j c k) (raised j d k) := by
  intro i
  by_cases e : j = k
  · subst k; cases i <;> simp [raised,lift,up,h _]
  · simpa [lift,raised,e,Ne.symm e] using h i

theorem Keeps.arg (h : Keeps r j c d) (k : Nat) :
    Keeps (under r k) j (localCut j c k) (localCut j d k) := by
  cases k
  · exact h
  · exact h.lifted _

theorem occ_ren (h : Keeps r j c d) (u : Ty) :
    occurs j d (rename r u) ↔ occurs j c u := by
  induction u generalizing r c d with
  | ground => rfl
  | var i =>
    rw [rename,occurs,occurs]
    by_cases e : j = 0
    · subst j; simp [h i]
    · simp [e]
  | arr _ _ i l => rw [rename,occurs,occurs,i h,l h]
  | all k _ i => rw [rename,occurs,occurs,i (h.lifted k)]
  | app k f _ i =>
    rw [rename,occurs,occurs,i (h.arg k)]
    by_cases e : j = k+1
    · subst j; simp [h f]
    · simp [e]

@[simp] theorem occ_op : occurs j 0 (operand (j+1) k a) ↔ occurs j 0 a := by
  apply occ_ren
  intro i; cases i <;> simp [under,lift,up]

@[simp] theorem occ_argOp : occurs j 0 (argOperand (j+1) a k) ↔ occurs j 0 a := by
  cases k <;> simp [argOperand]

theorem absent (h : ¬ occurs j c u) (a : Ty) : ht (inst j c a u) = ht u := by
  induction u generalizing c a with
  | ground => cases j <;> rfl
  | var i =>
    cases j with
    | zero => simp [occurs] at h; simp [inst,splice,h,ht]
    | succ => simp [inst,splice,ht]
  | arr _ _ i l =>
    simp [occurs] at h
    rw [instArr,ht,ht,i h.1,l h.2]
  | all _ _ i => rw [instAll,ht,ht,i h]
  | app k f _ i =>
    rw [occurs,not_or] at h
    simp only [instApp,h.1,ite_false,ht,i h.2]

theorem proper_graft (c : Nat) (a u : Ty) : ht u ≤ ht (inst 0 c a u) := by
  induction u generalizing c a with
  | ground | var => exact Nat.zero_le _
  | arr _ _ i l =>
    rw [instArr,ht,ht]
    have := i c a; have := l c a; omega
  | all _ _ i => rw [instAll,ht,ht]; exact Nat.succ_le_succ (i _ _)
  | app k f _ i =>
    have e : ¬(0 = k+1 ∧ c = f) := by omega
    simp only [instApp,e,ite_false,ht]
    exact Nat.add_le_add_right (i _ _) _

theorem retained (g : j ≤ 1) (h : occurs j c u) (a : Ty) :
    ht a ≤ ht (inst j c a u) := by
  induction u generalizing c a with
  | ground => contradiction
  | var i =>
    obtain ⟨rfl,rfl⟩ := h
    simp [inst,splice]
  | arr _ _ i l =>
    rw [occurs] at h
    rw [instArr,ht]
    rcases h with h|h
    · have := i h a; omega
    · have := l h a; omega
  | all k _ i =>
    rw [instAll,ht]
    have e := i h (operand j k a)
    rw [ht_operand] at e; omega
  | app k f _ i =>
    rw [occurs] at h
    by_cases e : j = k+1 ∧ c = f
    · have z : k = 0 := by omega
      subst k
      obtain ⟨rfl,rfl⟩ := e
      simp only [instApp,true_and,ite_true,plugAt]
      exact proper_graft _ _ _
    · simp only [instApp,e,ite_false,ht]
      have s := i (h.resolve_left e) (argOperand j a k)
      rw [ht_argOperand] at s; omega

theorem quiet (h : ¬ occurs j 0 a) (c : Nat) (u : Ty) :
    ht (inst (j+1) c a u) ≤ ht a + ht u := by
  induction u generalizing c a with
  | ground => exact Nat.zero_le _
  | var i => simp [inst,splice,ht]
  | arr x y i l =>
    have := i h c; have := l h c
    rw [instArr,ht,ht]; omega
  | all k x i =>
    have z := i (a := operand (j+1) k a) (by simpa using h) (raised (j+1) c k)
    rw [ht_operand] at z
    rw [instAll,ht,ht]; omega
  | app k f x i =>
    have z := i (a := argOperand (j+1) a k) (by simpa using h) (localCut (j+1) c k)
    rw [ht_argOperand] at z
    rw [instApp]; dsimp
    split
    · rw [plugAt,absent h]; omega
    · rw [ht,ht]; omega

theorem child (g : j ≤ 1) (old : ht a + ht (.app k f u) ≤ H)
    (now : ht (inst (j+1) c a (.app k f u)) ≤ H) :
    ht (inst (j+1) (localCut (j+1) c k) (argOperand (j+1) a k) u) ≤ H := by
  rw [ht] at old
  rw [instApp] at now; dsimp at now
  split at now
  · rw [plugAt] at now
    by_cases e : occurs j 0 a
    · exact Nat.le_trans (retained g e _) now
    · have p := quiet (j := j) (a := argOperand (j+1) a k) (by simpa using e) (localCut (j+1) c k) u
      rw [ht_argOperand] at p; omega
  · rw [ht] at now; omega

theorem zeroCost (ha : ht a ≤ H) (hr : ht (inst 0 c a u) ≤ H) : cost 0 c a u ≤ H :=
  Nat.max_le.mpr ⟨ha,Nat.max_le.mpr ⟨Nat.le_trans (proper_graft _ _ _) hr,hr⟩⟩

theorem zero (ha : ht a ≤ H) (hr : ht (inst 0 c a u) ≤ H) : scan 0 c a u ≤ H := by
  induction u generalizing c a with
  | ground | var => exact zeroCost ha hr
  | arr x y i l =>
    rw [scanArr]
    refine Nat.max_le.mpr ⟨zeroCost ha hr,Nat.max_le.mpr ⟨?_,?_⟩⟩
    · rw [instArr,ht] at hr
      exact i ha (by omega)
    · rw [instArr,ht] at hr
      exact l ha (by omega)
  | all k x i =>
    have b := zeroCost ha hr
    rw [scanAll]
    rw [instAll,ht] at hr
    exact Nat.max_le.mpr ⟨b,i (by simpa using ha) (by omega)⟩
  | app k f x i =>
    have e : ¬(0 = k+1 ∧ c = f) := by omega
    have b := zeroCost ha hr
    simp only [instApp,e,ite_false,ht] at hr
    simp only [scanApp,e,ite_false,Nat.max_zero]
    exact Nat.max_le.mpr ⟨b,i (by simpa using ha) (by omega)⟩

theorem localCost (ha : ht a + ht u ≤ H) (hr : ht (inst j c a u) ≤ H) :
    cost j c a u ≤ H := by unfold cost; omega

/-- With no matching head the lower request never fires. -/
theorem inactive (h : ¬ occurs j c u) (ha : ht a ≤ H) (hu : ht u ≤ H) :
    scan j c a u ≤ H := by
  induction u generalizing c a with
  | ground | var =>
    have r : cost j c a _ ≤ H := Nat.max_le.mpr ⟨ha,Nat.max_le.mpr
      ⟨hu,by rw [absent h]; exact hu⟩⟩
    cases j <;> exact r
  | arr x y i l =>
    rw [scanArr]; simp only [cost,absent h]
    rw [occurs,not_or] at h
    rw [ht] at hu
    have := i h.1 ha (by omega); have := l h.2 ha (by omega)
    rw [ht]; omega
  | all k x i =>
    rw [scanAll]; simp only [cost,absent h]
    rw [occurs] at h
    rw [ht] at hu
    have := i h (a := operand j k a) (by simpa using ha) (by omega)
    rw [ht]; omega
  | app k f x i =>
    rw [scanApp]; simp only [cost,absent h]
    rw [occurs,not_or] at h
    rw [ht] at hu
    have := i h.2 (a := argOperand j a k) (by simpa using ha) (by omega)
    rw [ht,ite_eq_right h.1]; omega

/-- The active operand survives, or else its lower request is inactive.
The extra term is needed only when that lower grade is positive. -/
theorem pos (g : j ≤ 1) (lo : ∀ x v H, ht x ≤ H → ht v ≤ H → ht (inst j 0 x v) ≤ H →
    (j = 1 → occurs j 0 v → ht x + ht v ≤ H) → scan j 0 x v ≤ H)
    (ha : ht a + ht u ≤ H) (hr : ht (inst (j+1) c a u) ≤ H)
    (paid : j = 1 → occurs j 0 a → ht (inst (j+1) c a u) + ht a ≤ H) :
    scan (j+1) c a u ≤ H := by
  induction u generalizing c a with
  | ground | var => exact localCost ha hr
  | arr x y i l =>
    have b := localCost ha hr
    rw [instArr,ht] at hr
    rw [ht] at ha
    rw [scanArr]
    simp only [instArr,ht] at paid
    refine Nat.max_le.mpr ⟨b,Nat.max_le.mpr
      ⟨i (by omega) (by omega) ?_,l (by omega) (by omega) ?_⟩⟩ <;>
      intro e h <;> have := paid e h <;> omega
  | all k x i =>
    have b := localCost ha hr
    rw [instAll,ht] at hr
    rw [ht] at ha
    rw [scanAll]
    refine Nat.max_le.mpr ⟨b,i (by rw [ht_operand]; omega) (by omega) ?_⟩
    intro e h
    have s := paid e (by simpa using h)
    rw [instAll,ht] at s; rw [ht_operand]; omega
  | app k f x i =>
    have b := localCost ha hr
    have z := child g ha hr
    rw [ht] at ha
    have t : j = 1 → occurs j 0 a →
        ht (inst (j+1) (localCut (j+1) c k) (argOperand (j+1) a k) x) + ht a ≤ H := by
      intro e h
      have y := paid e h
      rw [instApp] at y; dsimp at y
      split at y
      · rw [plugAt] at y
        exact Nat.le_trans (Nat.add_le_add_right (retained g h _) _) y
      · rw [ht] at y; omega
    rw [scanApp]
    refine Nat.max_le.mpr ⟨b,Nat.max_le.mpr ⟨i (by rw [ht_argOperand]; omega) z
      (by simpa using t), ?_⟩⟩
    split
    · rename_i e
      rw [instApp] at hr; dsimp at hr
      rw [ite_eq_left e,plugAt] at hr
      exact lo _ _ _ z (by omega) hr t
    · exact Nat.zero_le _

theorem one (ha : ht a + ht u ≤ H) (hr : ht (inst 1 c a u) ≤ H) : scan 1 c a u ≤ H :=
  pos (j := 0) (by decide) (fun _ _ _ p _ q _ => zero p q) ha hr (by intro h; contradiction)

theorem two (g : j ≤ 2) (ha : ht a ≤ H) (hu : ht u ≤ H) (hr : ht (inst j c a u) ≤ H) :
    scan j c a u ≤ 2 * H := by
  have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases cases with rfl|rfl|rfl
  · have := zero ha hr; omega
  · exact one (by omega) (by omega)
  · change ht (inst (1+1) c a u) ≤ H at hr
    apply pos (j := 1) (by decide) _ (by omega) (by omega) (by intros; omega)
    intro x v h p q r t
    by_cases e : occurs 1 0 v
    · exact one (t rfl e) r
    · exact inactive e p q

/-- Include the normalized result of every specialization, whether or not
it is reused. When results are omitted from the input, computing this number
can itself require normalization. -/
def marked {Γ m a} : Deriv Γ m a → Nat
  | .var (a := t) _ => ht t
  | .lam (a := t) (u := b) d => max (ht (.arr t b)) (marked d)
  | .app (b := t) d e => max (ht t) (max (marked d) (marked e))
  | .z => 0
  | .q d => marked d
  | .gen (j := l) (a := t) d => max (ht (.all l t)) (marked d)
  | .spec (j := j) (a := t) x d =>
      max (ht x) (max (ht t) (max (ht (inst j 0 x t)) (marked d)))

theorem pre {Γ m a} (d : Deriv Γ m a) (g : Factor.used d ≤ 2) (h : marked d ≤ H) :
    height d ≤ 2 * H := by
  induction d with
  | var => rw [marked] at h; rw [height]; omega
  | z => exact Nat.zero_le _
  | lam _ i | gen _ i =>
    rw [marked] at h
    rw [height]; exact Nat.max_le.mpr ⟨by omega,i g (by omega)⟩
  | app d e i l =>
    rw [Factor.used] at g
    rw [marked] at h
    rw [height]
    exact Nat.max_le.mpr ⟨by omega,Nat.max_le.mpr
      ⟨i (by omega) (by omega),l (by omega) (by omega)⟩⟩
  | q d i => exact i g h
  | spec x d i =>
    rw [Factor.used] at g
    rw [marked] at h
    rw [height]
    exact Nat.max_le.mpr ⟨two (by omega) (by omega) (by omega) (by omega),
      i (by omega) (by omega)⟩

theorem total {Γ m a} (d : Deriv Γ m a) (g : Factor.used d ≤ 2) :
    height d ≤ 2 * marked d := pre d g (Nat.le_refl _)

namespace Sharp

/-- A source family witnessing the leading factor two in the request
bound, not lower bounding a chosen implementation's least execution width. -/
def chain : Nat → Ty → Ty
  | 0, t => t
  | n+1, t => .arr .ground (chain n t)

def A (n : Nat) := chain (n+10) .ground
def B (n : Nat) := Ty.app 1 0 (chain n (.app 1 0 .ground))

def family (n : Nat) := Deriv.spec (j := 2) (A n)
  (Deriv.gen (j := 2) (Γ := []) (Capture4.I (B n)))

theorem chain_ht (n : Nat) (u : Ty) : ht (chain n u) = n + ht u := by
  induction n <;> simp_all [chain,ht] <;> omega

theorem rename_chain (n : Nat) (r : Rename) :
    rename r (chain n .ground) = chain n .ground := by
  induction n <;> simp_all [chain,rename]

theorem inst_chain (n : Nat) (j c : Nat) (a u : Ty) :
    inst j c a (chain n u) = chain n (inst j c a u) := by
  induction n with
  | zero => rfl
  | succ _ i =>
    rw [chain,instArr,i]
    cases j <;> rfl

theorem contract (n : Nat) (u : Ty) : inst 2 0 (A n) (.app 1 0 u) = A n := by
  rw [instApp]
  simp only [true_and,ite_true,plugAt,A,inst_chain]
  rfl

theorem grade (n : Nat) : Factor.used (family n) = 2 := rfl

theorem marked_family (n : Nat) : marked (family n) = n + 12 := by
  simp only [family,marked,Capture4.I,Capture4.same]
  rw [instArr,show inst 2 0 (A n) (B n) = A n from contract n _]
  simp only [B,A,ht,chain_ht]; omega

theorem sharp (n : Nat) : 2*n + 10 ≤ height (family n) := by
  have s := spec (D := Deriv.gen (j := 2) (Γ := []) (Capture4.I (B n)))
    (x := A n) (Nat.le_refl _)
  have h := s.arr.1.app.bounds.2.2
  have r : argOperand 2 (A n) 1 = A n := rename_chain _ _
  change ht (inst 2 0 (argOperand 2 (A n) 1) (chain n (.app 1 0 .ground))) ≤ height (family n) at h
  rw [r,inst_chain,contract,chain_ht] at h
  simp only [A,chain_ht,ht] at h
  exact Nat.le_trans (by omega) h

/-- Close the family at ground. Nothing in these estimates uses observation:
the erasure of every member is simply (λ_.z) (λx.x). -/
def closed (n : Nat) : Deriv [] (.app (.lam .z) Capture4.idm) .ground :=
  .app (.lam .z) (family n)

theorem witness (n : Nat) : Factor.used (closed n) = 2 ∧
    marked (closed n) = n + 12 ∧ 2*n + 10 ≤ height (closed n) := by
  refine ⟨rfl,?_,?_⟩
  · rw [closed,marked,marked_family]
    simp only [marked,Capture4.same]
    rw [instArr,show inst 2 0 (A n) (B n) = A n from contract n _]
    simp only [A,ht,chain_ht]; omega
  · exact Nat.le_trans (sharp n) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

end Sharp

end Aperture.Tier.Scan.Small
