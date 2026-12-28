/-! # Cantor diagonal pairing (legacy namespace preserved) -/
namespace Aperture.Batch
def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + n + 1

def encode (i j : Nat) := tri (i+j) + j

def decode : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 => match decode n with
    | (0,j) => (j+1,0)
    | (i+1,j) => (i,j+1)

theorem decoded (i j : Nat) : decode (encode i j) = (i,j) := by
  suffices ∀ n i j, i+j = n → decode (encode i j) = (i,j) from this _ i j rfl
  intro n
  induction n with
  | zero =>
    intro i j h
    obtain ⟨rfl,rfl⟩ : i = 0 ∧ j = 0 := by omega
    rfl
  | succ n ih =>
    intro i j h
    induction j generalizing i with
    | zero =>
      have e : i = n+1 := by omega
      subst i
      rw [show encode (n+1) 0 = encode 0 n + 1 by simp [encode,tri],decode,ih 0 n (by omega)]
    | succ j inner =>
      have e : i+1+j = n+1 := by rw [Nat.succ_add]; exact h
      rw [show encode i (j+1) = encode (i+1) j + 1 by
        unfold encode; rw [show i+(j+1) = i+1+j by omega]; omega, decode,inner (i+1) e]

theorem encoded (n : Nat) : encode (decode n).1 (decode n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [decode]
    cases e : decode n with
    | mk i j =>
      rw [e] at ih
      cases i with
      | zero => simp [encode,tri] at ih ⊢; omega
      | succ i =>
        simp only [encode] at ih ⊢
        rw [show i+(j+1) = i+1+j by omega]
        omega

end Aperture.Batch
