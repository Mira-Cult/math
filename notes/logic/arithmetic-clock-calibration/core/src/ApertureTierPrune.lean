import ApertureTierAlias

/-! Discard unrequested grades, including high neutral heads that
occur in the arguments of low active occurrences. The erasure of
the term remains literally the same. -/
namespace Aperture.Tier.Prune
open Scan (instArr instAll plugAt)
open Alias (applyInst)
open Aperture.Tier.Factor (used)
open Aperture.Pure (T)

def capTy (g : Nat) : Ty → Ty
  | .ground => .ground
  | .var i => .var i
  | .arr u v => .arr (capTy g u) (capTy g v)
  | .all j u => if j ≤ g then .all j (capTy g u) else capTy g u
  | .app k f u => if k+1 ≤ g then .app k f (capTy g u) else .ground

def Agree (g : Nat) (r s : Rename) := ∀ k, k ≤ g → r k = s k

variable {g j k c : Nat} {r s : Rename}

theorem Agree.both (p : Agree g r s) (j : Nat) : Agree g (lift r j) (lift s j) := by
  intro k h
  simp only [lift,p k h]

theorem Agree.left (p : Agree g r s) (over : g < j) : Agree g (lift r j) s := by
  intro k h
  simp only [lift,p k h,ite_eq_right (show j ≠ k by omega)]

theorem Agree.argument (p : Agree g r s) (k : Nat) : Agree g (under r k) (under s k) := by
  cases k
  · exact p
  · exact p.both _

theorem natural (p : Agree g r s) (u : Ty) : capTy g (rename r u) = rename s (capTy g u) := by
  induction u generalizing r s with
  | ground => rfl
  | var i => simp only [rename,capTy,p 0 (Nat.zero_le _)]
  | arr u v l h => simp only [rename,capTy,l p,h p]
  | all k u i =>
    by_cases e : k ≤ g
    · simp only [rename,capTy,e,ite_true,i (p.both k)]
    · simp only [rename,capTy,e,ite_false,i (p.left (Nat.lt_of_not_ge e))]
  | app k f u i =>
    by_cases e : k+1 ≤ g
    · simp only [rename,capTy,e,ite_true,i (p.argument k),p _ e]
    · simp only [rename,capTy,e,ite_false]

theorem capRename (g : Nat) (r : Rename) (u : Ty) :
    capTy g (rename r u) = rename r (capTy g u) :=
  natural (fun _ _ => rfl) u

def unit : Rename := fun _ i => i

theorem liftUnit (k : Nat) : lift unit k = unit := by
  funext j i
  by_cases e : k = j
  · cases i <;> simp [lift,unit,up,e]
  · simp [lift,e]

theorem underUnit (k : Nat) : under unit k = unit := by
  cases k
  · rfl
  · exact liftUnit _

theorem renameUnit (u : Ty) : rename unit u = u := by
  induction u <;> simp only [rename, liftUnit, underUnit, *] <;> rfl

theorem agreeHigh (e : g < k) : Agree g (bump k) unit := by
  intro j h
  funext i
  simp only [bump,unit,ite_eq_right (show k ≠ j by omega)]

theorem high (e : g < k) (u : Ty) : capTy g (rename (bump k) u) = capTy g u := by
  rw [natural (agreeHigh e),renameUnit]

theorem highOperand (e : g < k) (j : Nat) (u : Ty) :
    capTy g (operand j k u) = capTy g u := by
  rw [operand,natural ((agreeHigh e).argument j),underUnit,renameUnit]

theorem lowOperand (g j k : Nat) (u : Ty) :
    capTy g (operand j k u) = operand j k (capTy g u) :=
  capRename _ _ _

theorem lowArg (g j k : Nat) (u : Ty) :
    capTy g (argOperand j u k) = argOperand j (capTy g u) k := by
  cases k
  · rfl
  · exact lowOperand _ _ _ _

theorem oneGrade (e : j ≤ g) (lowerStep : ∀ a v,
    capTy g (plugAt j a v) = plugAt j (capTy g a) (capTy g v))
    (c : Nat) (x u : Ty) :
    capTy g (inst j c x u) = inst j c (capTy g x) (capTy g u) := by
  induction u generalizing c x with
  | ground => cases j <;> rfl
  | var i =>
    cases j
    · by_cases h : c = i <;> simp [capTy,inst,splice,h]
    · rfl
  | arr u v l r => rw [instArr,capTy,capTy,instArr,l,r]
  | all k u i =>
    by_cases keep : k ≤ g
    · simp only [instAll,capTy,keep,ite_true,i,lowOperand]
    · simp only [instAll,capTy,keep,ite_false,i,
        highOperand (Nat.lt_of_not_ge keep),raised,ite_eq_right (show j ≠ k by omega)]
  | app k f u i =>
    by_cases keep : k+1 ≤ g
    · rw [capTy,ite_eq_left keep,applyInst,applyInst]
      dsimp only
      by_cases hit : j = k+1 ∧ c = f
      · rw [ite_eq_left hit,ite_eq_left hit,lowerStep,i,lowArg]
      · rw [ite_eq_right hit,ite_eq_right hit,capTy,ite_eq_left keep,i,lowArg]
    · have miss : ¬ (j = k+1 ∧ c = f) := by omega
      rw [applyInst]
      simp only [miss,ite_false,capTy,keep]
      cases j <;> rfl

theorem capInst (e : j ≤ g) (c : Nat) (x u : Ty) :
    capTy g (inst j c x u) = inst j c (capTy g x) (capTy g u) := by
  induction j generalizing c x u with
  | zero => exact oneGrade e (fun _ _ => rfl) c x u
  | succ j i => exact oneGrade e (fun a v => i (by omega) 0 v a) c x u

/-- Syntactic grade bound, including neutral heads in completely unused fields. -/
def Low (g : Nat) : Ty → Prop
  | .ground | .var _ => True
  | .arr a b => Low g a ∧ Low g b
  | .all j u => j ≤ g ∧ Low g u
  | .app j _ u => j+1 ≤ g ∧ Low g u

theorem capLow (g : Nat) (a : Ty) : Low g (capTy g a) := by
  induction a with
  | ground | var => exact True.intro
  | arr _ _ l r => exact ⟨l,r⟩
  | all k u i =>
    by_cases h : k ≤ g
    · rw [capTy,ite_eq_left h]; exact ⟨h,i⟩
    · rw [capTy,ite_eq_right h]; exact i
  | app k f u i =>
    by_cases h : k+1 ≤ g
    · rw [capTy,ite_eq_left h]; exact ⟨h,i⟩
    · rw [capTy,ite_eq_right h]; exact True.intro

theorem Low.fixed {a : Ty} (p : Low g a) : capTy g a = a := by
  induction a with
  | ground | var => rfl
  | arr _ _ l r => rw [capTy,l p.1,r p.2]
  | all _ _ i | app _ _ _ i => rw [capTy,ite_eq_left p.1,i p.2]

theorem Low.closed {a u : Ty} (e : j ≤ g) (x : Low g a) (y : Low g u) :
    Low g (inst j c a u) := by
  have h := capLow g (inst j c a u)
  rw [capInst e,x.fixed,y.fixed] at h
  exact h

/-- A grade-bounded typing derivation. Every written type and every
specialization result is in the bound. Free type names are still allowed. -/
inductive At (g : Nat) : List Ty → T → Ty → Type where
  | var {Γ : List Ty} {i a} : Low g a → Γ[i]? = some a → At g Γ (.var i) a
  | lam {Γ b a u} : Low g a → At g (a::Γ) b u → At g Γ (.lam b) (.arr a u)
  | app {Γ f x a b} : At g Γ f (.arr a b) → At g Γ x a → At g Γ (.app f x) b
  | z {Γ} : At g Γ .z .ground
  | q {Γ k} : At g Γ k (.arr N .ground) → At g Γ (.q k) .ground
  | gen {Γ : List Ty} {j t a} : j ≤ g → At g (Γ.map (rename (bump j))) t a → At g Γ t (.all j a)
  | spec {Γ t j a} (x : Ty) : j ≤ g → Low g x → At g Γ t (.all j a) → At g Γ t (inst j 0 x a)

variable {Γ : List Ty} {m : T} {a : Ty}

theorem At.result (d : At g Γ m a) : Low g a := by
  induction d with
  | var l _ => exact l
  | lam p _ h => exact ⟨p,h⟩
  | app _ _ l _ => exact l.2
  | z | q => exact True.intro
  | gen e _ h => exact ⟨e,h⟩
  | spec _ e l _ h => exact Low.closed e l h.2

def At.erase {Γ m a} (d : At g Γ m a) : Deriv Γ m a :=
  match d with
  | .var _ p => .var p
  | .lam _ k => .lam k.erase
  | .app d e => .app d.erase e.erase
  | .z => .z
  | .q k => .q k.erase
  | .gen _ k => .gen k.erase
  | .spec x _ _ k => .spec x k.erase

theorem capN (g : Nat) : capTy g N = N := by
  simp [N,capTy]

def restrict {Γ m a} (d : Deriv Γ m a) (bound : used d ≤ g) :
    At g (Γ.map (capTy g)) m (capTy g a) :=
  match d with
  | .var h => .var (capLow _ _) (by rw [List.getElem?_map,h]; rfl)
  | .lam k => .lam (capLow _ _) (restrict k bound)
  | .app d e => .app (restrict d (Nat.max_le.mp bound).1) (restrict e (Nat.max_le.mp bound).2)
  | .z => .z
  | .q k => .q (by
    have p := restrict k bound
    rw [capTy,capN] at p
    exact p)
  | .gen (j := j) k => by
    have p := restrict k bound
    by_cases e : j ≤ g
    · rw [capTy,ite_eq_left e]
      apply At.gen e
      simpa only [List.map_map,Function.comp_def,capRename] using p
    · rw [capTy,ite_eq_right e]
      simpa only [List.map_map,Function.comp_def,high (Nat.lt_of_not_ge e)] using p
  | .spec x k => by
    have e := (Nat.max_le.mp bound).1
    have p := restrict k (Nat.max_le.mp bound).2
    rw [capTy,ite_eq_left e] at p
    rw [capInst e]
    exact At.spec _ e (capLow _ _) p

end Aperture.Tier.Prune
