
import ParameterFreeReaders.BuchholzSyntax
import ParameterFreeReaders.DecreasingWords

namespace ParameterFreeReaders.Buchholz

/-- One positive inductive-definition row. Earlier rows may be used in
the guard; the new row occurs only in the universal predecessor test. -/
def M (earlier : Nat → Term → Prop) (i : Nat) (t : Term) : Prop :=
  Legal t ∧ O i t ∧ ∀ j, j<i → ∀ u, u∈F j t → earlier j u

/-- Actual least accessibility rows in the ambient logic. This defines
the row predicates, not an encoded first-order ID derivation. -/
def W (i : Nat) : Term → Prop :=
  let Mi : Term → Prop := fun t => Legal t ∧ O i t ∧
    ∀ j, j<i → ∀ u, u∈F j t → W j u
  fun t => Mi t ∧ Acc (fun u v => Mi u ∧ LT u v) t
termination_by i

theorem W_iff (i : Nat) (t : Term) :
    W i t ↔ M W i t ∧ Acc (fun u v => M W i u ∧ LT u v) t := by
  rw [W]
  rfl

theorem W_guard {i t} (h : W i t) : M W i t :=
  ((W_iff i t).mp h).1

theorem W_closed {i t} (hM : M W i t)
    (h : ∀ u, LT u t → M W i u → W i u) : W i t := by
  apply (W_iff i t).mpr
  refine ⟨hM,Acc.intro t ?_⟩
  intro u hu
  exact ((W_iff i u).mp (h u hu.2 hu.1)).2

theorem W_least {i} (P : Term → Prop)
    (h : ∀ t, M W i t → (∀ u, LT u t → M W i u → P u) → P t)
    {t} (ht : W i t) : P t := by
  have acc := ((W_iff i t).mp ht).2
  have aux : ∀ t, Acc (fun u v => M W i u ∧ LT u v) t → M W i t → P t := by
    intro t acc
    induction acc with
    | intro t hp ih =>
      intro hm
      exact h t hm fun u hlu hmu => ih u ⟨hmu,hlu⟩ hmu
  exact aux t acc (W_guard ht)

def B (m : Nat) : Nat → Term
  | 0 => .zero
  | k+1 => D m (B m k)

def Bounded (m : Nat) : Term → Prop
  | .zero => True
  | .cons i a t => i≤m ∧ Bounded m a ∧ Bounded m t

def AllRows (m : Nat) (t : Term) : Prop :=
  Legal t ∧ ∀ i, i<m → ∀ u, u∈F i t → W i u

def N (m k : Nat) (t : Term) : Prop := AllRows m t ∧ LT t (B m k)

theorem B_mono_step (m k : Nat) : LT (B m k) (B m (k+1)) := by
  induction k with
  | zero => exact .zero
  | succ k ih => exact .arg ih

theorem B_mono {m k l : Nat} (h : k<l) : LT (B m k) (B m l) := by
  induction h with
  | refl => exact B_mono_step m k
  | step _ ih => exact trans ih (B_mono_step m _)

theorem G_B {i m k : Nat} (u : Term) (hu : u∈G i (B m k)) :
    ∃ j, j<k ∧ u=B m j := by
  induction k with
  | zero => simp [B,G] at hu
  | succ k ih =>
    by_cases h : m<i
    · simp [B,D,G,h] at hu
    · simp [B,D,G,h] at hu
      rcases hu with hu|hu
      · exact ⟨k,by omega,hu⟩
      · obtain ⟨j,hj,he⟩ := ih hu
        exact ⟨j,by omega,he⟩

theorem B_O (i m k : Nat) : O i (B m k) := by
  intro u hu
  obtain ⟨j,hj,rfl⟩ := G_B u hu
  exact B_mono hj

theorem B_legal (m k : Nat) : Legal (B m k) := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨ih,True.intro,B_O m m k,True.intro⟩

theorem cut_legal (m k : Nat) : Legal (D 0 (B m k)) :=
  ⟨B_legal m k,True.intro,B_O 0 m k,True.intro⟩

theorem B_bounded (m k : Nat) : Bounded m (B m k) := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨Nat.le_refl _,ih,True.intro⟩

#print axioms W_closed
#print axioms W_least
#print axioms B_legal
#print axioms cut_legal

end ParameterFreeReaders.Buchholz

