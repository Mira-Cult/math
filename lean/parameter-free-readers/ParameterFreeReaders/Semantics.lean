import ParameterFreeReaders.Language

namespace ParameterFreeReaders

abbrev Candidate := Value → Prop
abbrev Assignment := Nat → Candidate
abbrev Op := Nat → Nat → Nat → Nat

def extend (C : Candidate) (ρ : Assignment) : Assignment
  | 0 => C
  | n+1 => ρ n

/-- A continuation accepts every value in the candidate. -/
def Good (op : Op) (C : Candidate) (k : Stack) : Prop :=
  ∀ v, C v → Acc (Step op) (.ret v k)

def Comp (op : Op) (C : Candidate) (t : Term) (e : List Value) : Prop :=
  ∀ k, Good op C k → Acc (Step op) (.eval t e k)

def numerals : Candidate := fun v => ∃ n, v = .num n

def Arrow (op : Op) (A B : Candidate) : Candidate := fun v =>
  ∃ t e, v = .lam t e ∧ ∀ x, A x → Comp op B t (x::e)

def Universal (op : Op) (F : Candidate → Candidate) : Candidate := fun v =>
  ∃ t e, v = .poly t e ∧ ∀ C, Comp op (F C) t e

/-- Ambient interpretation. This uses Lean's Prop universe; in contrast to
the paper's object-system upper bound, it does not itself stratify
comprehension by level. -/
def interp (op : Op) : Ty → Assignment → Candidate
  | .nat, _ => numerals
  | .var i, ρ => ρ i
  | .arr a b, ρ => Arrow op (interp op a ρ) (interp op b ρ)
  | .all b, ρ => Universal op (fun C => interp op b (extend C ρ))

theorem extend_rename (C : Candidate) (ρ : Assignment) (r : Nat → Nat) :
    (fun i => extend C ρ (Ty.liftRen r i)) = extend C (fun i => ρ (r i)) := by
  funext i; cases i <;> rfl

theorem interp_rename (op : Op) (a : Ty) (r : Nat → Nat) (ρ : Assignment) :
    interp op (a.rename r) ρ = interp op a (fun i => ρ (r i)) := by
  induction a generalizing r ρ with
  | nat => rfl
  | var => rfl
  | arr a b ia ib => simp only [Ty.rename,interp,ia,ib]
  | all b ih =>
    simp only [Ty.rename,interp]
    congr 1
    funext C
    rw [ih, extend_rename]

theorem extend_subst (op : Op) (C : Candidate) (ρ : Assignment) (s : Nat → Ty) :
    (fun i => interp op (Ty.liftSub s i) (extend C ρ)) =
      extend C (fun i => interp op (s i) ρ) := by
  funext i
  cases i with
  | zero => rfl
  | succ n =>
    simp only [Ty.liftSub,interp_rename,extend]

theorem interp_subst (op : Op) (a : Ty) (s : Nat → Ty) (ρ : Assignment) :
    interp op (a.subst s) ρ = interp op a (fun i => interp op (s i) ρ) := by
  induction a generalizing s ρ with
  | nat => rfl
  | var => rfl
  | arr a b ia ib => simp only [Ty.subst,interp,ia,ib]
  | all b ih =>
    simp only [Ty.subst,interp]
    congr 1
    funext C
    rw [ih, extend_subst]

theorem interp_instantiate (op : Op) (a b : Ty) (ρ : Assignment) :
    interp op (b.instantiate a) ρ = interp op b (extend (interp op a ρ) ρ) := by
  unfold Ty.instantiate
  rw [interp_subst]
  congr 1
  funext i
  cases i <;> rfl

/-- Candidate assignment is irrelevant on all variables outside the
given closedness depth. This is the semantic form of the parameter-free
restriction, independent of normalization. -/
theorem interp_closedAt (op : Op) (a : Ty) (n : Nat) (h : a.closedAt n)
    (ρ σ : Assignment) (hq : ∀ i, i<n → ρ i=σ i) :
    interp op a ρ = interp op a σ := by
  induction a generalizing n ρ σ with
  | nat => rfl
  | var i => exact hq i h
  | arr a b ia ib =>
    simp only [Ty.closedAt] at h
    simp only [interp, ia n h.1 ρ σ hq, ib n h.2 ρ σ hq]
  | all b ih =>
    simp only [Ty.closedAt] at h
    simp only [interp]
    congr 1
    funext C
    apply ih (n+1) h
    intro i hi
    cases i with
    | zero => rfl
    | succ j => exact hq j (by omega)

theorem parameterFreeUniversalIndependent (op : Op) (b : Ty)
    (h : (Ty.all b).parameterFree) (ρ σ : Assignment) :
    interp op (.all b) ρ = interp op (.all b) σ := by
  apply interp_closedAt op (.all b) 0 h.1
  intro i hi
  omega

def EnvGood (op : Op) (ρ : Assignment) (Γ : List Ty) (e : List Value) : Prop :=
  ∀ (i : Nat) (a : Ty), Γ[i]? = some a → ∃ v, e[i]? = some v ∧ interp op a ρ v

theorem envCons {op ρ Γ e a v} (h : EnvGood op ρ Γ e)
    (hv : interp op a ρ v) : EnvGood op ρ (a::Γ) (v::e) := by
  intro i b hb
  cases i with
  | zero =>
    simp at hb
    subst b
    exact ⟨v,rfl,hv⟩
  | succ j =>
    exact h j b hb

theorem envLift {op ρ Γ e} (h : EnvGood op ρ Γ e) (C : Candidate) :
    EnvGood op (extend C ρ) (Γ.map (Ty.rename Nat.succ)) e := by
  intro i a ha
  rw [List.getElem?_map] at ha
  cases hG : Γ[i]? with
  | none => simp [hG] at ha
  | some b =>
    simp [hG] at ha
    subst a
    obtain ⟨v,hv,hval⟩ := h i b hG
    refine ⟨v,hv,?_⟩
    rw [interp_rename]
    exact hval

end ParameterFreeReaders
