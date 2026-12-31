import FiniteOrderAnalysis.Internal.ApertureTierZeroGrade

/-! Grade-pruning stage for the actual addressed proof compiler.
The checked source term is preserved literally while unused
high-kind annotations and never-instantiated generalizations vanish.
-/
namespace NativeQuery.AddressedGradePrune
open Aperture.Tier
open Aperture.Tier.Native.Ask
open Aperture.Pure.Oracle (E)
open Aperture.Tier.Source.Target

def prune (g : Nat) : Ty → Ty
  | .ground => .ground
  | .var i => .var i
  | .arr a b => .arr (prune g a) (prune g b)
  | .all j a => if j ≤ g then .all j (prune g a) else prune g a
  | .app j f a => if j+1 ≤ g then .app j f (prune g a) else .ground

theorem liftAgree {g j : Nat} {r s : Rename}
    (h : ∀ k, k ≤ g → r k = s k) : ∀ k, k ≤ g → lift r j k = lift s j k := by
  intro k hk
  unfold lift
  rw [h k hk]

theorem underAgree {g j : Nat} {r s : Rename}
    (h : ∀ k, k ≤ g → r k = s k) : ∀ k, k ≤ g → under r j k = under s j k := by
  cases j with
  | zero => exact h
  | succ j => exact liftAgree h

theorem renamePruned (g : Nat) (t : Ty) (r s : Rename)
    (h : ∀ k, k ≤ g → r k = s k) :
    rename r (prune g t) = rename s (prune g t) := by
  induction t generalizing r s with
  | ground => rfl
  | var i => simp [prune,rename,h 0 (Nat.zero_le _)]
  | arr a b ihA ihB => simp [prune,rename,ihA r s h,ihB r s h]
  | all j a ih =>
    by_cases hj : j ≤ g
    · simp [prune,hj,rename,ih _ _ (liftAgree h)]
    · simp [prune,hj,ih r s h]
  | app j f a ih =>
    by_cases hj : j+1 ≤ g
    · simp [prune,hj,rename,h (j+1) hj,ih _ _ (underAgree h)]
    · simp [prune,hj,rename]

theorem eraseRename (g : Nat) (t : Ty) (r : Rename) :
    prune g (rename r t) = rename r (prune g t) := by
  induction t generalizing r with
  | ground | var => rfl
  | arr a b ihA ihB => simp [prune,rename,ihA,ihB]
  | all j a ih =>
    by_cases hj : j ≤ g
    · simp [prune,rename,hj,ih]
    · simp only [rename,prune,hj,ite_false,ih]
      apply renamePruned
      intro k hk
      unfold lift
      have ne : j ≠ k := by omega
      simp [ne]
  | app j f a ih =>
    by_cases hj : j+1 ≤ g
    · simp [prune,rename,hj,ih]
    · simp [prune,rename,hj]

theorem eraseOperand (g j k : Nat) (a : Ty) :
    prune g (operand j k a) = operand j k (prune g a) :=
  eraseRename _ _ _

theorem eraseArgOperand (g j k : Nat) (a : Ty) :
    prune g (argOperand j a k) = argOperand j (prune g a) k := by
  cases k with
  | zero => rfl
  | succ k => exact eraseOperand _ _ _ _


theorem liftId (k : Nat) : lift (fun _ => id) k = fun _ => id := by
  funext l i
  unfold lift
  split
  · cases i <;> rfl
  · rfl

theorem underId (k : Nat) : under (fun _ => id) k = fun _ => id := by
  cases k with
  | zero => rfl
  | succ k => exact liftId k

theorem renameIdentity (t : Ty) : rename (fun _ => id) t = t := by
  induction t <;> simp [rename,liftId,underId, *]

theorem highOperand (g j k : Nat) (a : Ty) (hk : ¬ k ≤ g) :
    operand j k (prune g a) = prune g a := by
  unfold operand
  have h : ∀ l, l ≤ g → under (bump k) j l = (fun _ => id) l := by
    intro l hl
    have ne : k ≠ l := by omega
    have hb : bump k l = id := by funext i; simp [bump,ne]
    cases j with
    | zero => exact hb
    | succ j =>
      change lift (bump k) j l = id
      unfold lift
      rw [hb]
      split
      · funext i; cases i <;> rfl
      · rfl
  rw [renamePruned g a _ _ h,renameIdentity]

theorem eraseSplice (g j : Nat) (hj : j ≤ g)
    (act act' : Ty → Ty → Ty)
    (hact : ∀ a b, prune g (act a b) = act' (prune g a) (prune g b))
    (t a : Ty) (c : Nat) :
    prune g (splice j act c a t) = splice j act' c (prune g a) (prune g t) := by
  induction t generalizing c a with
  | ground => rfl
  | var i =>
    simp only [splice,prune]
    split <;> try rfl
    split <;> rfl
  | arr u v ihu ihv => simp [splice,prune,ihu,ihv]
  | all k b ih =>
    by_cases hk : k ≤ g
    · simp [splice,prune,hk,ih,eraseOperand]
    · simp only [splice,prune,hk,ite_false,ih,eraseOperand]
      have ne : j ≠ k := by omega
      rw [show raised j c k = c from by simp [raised,ne],highOperand _ _ _ _ hk]
  | app k f u ih =>
    by_cases hk : k+1 ≤ g
    · simp only [splice,prune,hk,ite_true]
      split
      next h =>
        split
        · rw [hact,ih,eraseArgOperand]
        · simp [prune,hk,ih,eraseArgOperand]
      next h => simp [prune,hk,ih,eraseArgOperand]
    · have ne : j ≠ k+1 := by omega
      simp [splice,prune,hk,ne]

theorem eraseInst (g j : Nat) (hj : j ≤ g) (c : Nat) (a t : Ty) :
    prune g (inst j c a t) = inst j c (prune g a) (prune g t) := by
  induction j generalizing c a t with
  | zero => exact eraseSplice _ _ hj _ _ (by intro a b; rfl) _ _ _
  | succ j ih =>
    exact eraseSplice _ _ hj _ _ (fun a b => ih (by omega) 0 b a) _ _ _

theorem sourceRequests {n : Nat} (i : Input n) :
    requests (oracle i).typed ≤ n-2 := by
  rw [Static.fromProof,←Static.grade]
  exact Static.gradeLimit i


theorem eraseContext (h : Nat) (r : Rename) (Γ : List Ty) :
    (Γ.map (rename r)).map (prune h) = (Γ.map (prune h)).map (rename r) := by
  rw [List.map_map,List.map_map]
  exact List.map_congr_left (fun t _ => eraseRename _ _ _)

theorem highContext (h j : Nat) (hj : ¬ j ≤ h) (Γ : List Ty) :
    (Γ.map (prune h)).map (rename (bump j)) = Γ.map (prune h) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro t _
  change rename (bump j) (prune h t) = prune h t
  rw [renamePruned h t (bump j) (fun _ => id) (by
    intro k hk
    have ne : j ≠ k := by omega
    funext i; simp [bump,ne]),renameIdentity]

/-- Removing unused type generalizations does not change the source
program at all. The data-valued typing derivation is transformed. -/
def pruneCheck {g h : Nat} {Γ : List Ty} {t : E} {a : Ty}
    (d : Check g Γ t a) (bound : requests d ≤ h) :
    Check h (Γ.map (prune h)) t (prune h a) :=
  match d with
  | .ret e =>
    Check.ret (by rw [List.getElem?_map,e]; rfl)
  | .lam d => Check.lam (pruneCheck d bound)
  | .zero => Check.zero
  | .succ e => Check.succ (by rw [List.getElem?_map,e]; rfl)
  | .call f x => Check.call (by rw [List.getElem?_map,f]; rfl) (by rw [List.getElem?_map,x]; rfl)
  | .bind p q =>
    Check.bind (pruneCheck p ((Nat.max_le.mp bound).1)) (pruneCheck q ((Nat.max_le.mp bound).2))
  | .recN z f n =>
    Check.recN (by rw [List.getElem?_map,z]; rfl)
      (by rw [List.getElem?_map,f]; rfl) (by rw [List.getElem?_map,n]; rfl)
  | .gen (j := j) v d => by
    have ih' := pruneCheck d bound
    rw [eraseContext] at ih'
    by_cases hj : j ≤ h
    · rw [prune,ite_eq_left hj]
      exact Check.gen v ih'
    · rw [prune,ite_eq_right hj]
      rw [highContext _ _ hj] at ih'
      exact ih'
  | .spec (j := j) x e v d => by
    have hj : j ≤ h := (Nat.max_le.mp bound).1
    have ih' := pruneCheck d ((Nat.max_le.mp bound).2)
    rw [prune,ite_eq_left hj] at ih'
    rw [eraseInst _ _ hj]
    exact Check.spec (prune h x) hj v ih'
termination_by structural d

/-- The original arbitrary-proof compiler now returns a typing
derivation using only retained kinds at its true finite grade. No
configuration or evaluation of the addressed program is changed. -/
def gradeRestricted {n : Nat} (i : Input n) :
    Source (n-2) where
  term := (oracle i).term
  typed := pruneCheck (oracle i).typed (sourceRequests i)

theorem sameProgram {n : Nat} (i : Input n) :
    (gradeRestricted i).term = (oracle i).term := rfl

#print axioms pruneCheck
#print axioms gradeRestricted
#print axioms sameProgram
#print axioms eraseRename
#print axioms highOperand
#print axioms eraseInst
#print axioms sourceRequests
end NativeQuery.AddressedGradePrune
