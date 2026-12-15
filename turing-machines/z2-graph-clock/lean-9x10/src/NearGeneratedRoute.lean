import Z2LexicalBM4Shadow

namespace NearGeneratedRoute
open Z2LexicalBM4Shadow

def near (h : Nat) : Matrix :=
  [List.replicate h 0, List.replicate h 1, 2 :: List.replicate (h-1) 0]

def repeatedPair (n : Nat) : List Nat := (List.replicate n [1,0]).flatten

/-- Starting with H-k extra rows, issue the shortest current shrink group,
    then increment the extra-row count as the actual positive parent falls. -/
def down (excess : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => 1 :: (repeatedPair (excess+1) ++ down (excess+1) n)

def word (h : Nat) : List Nat := 2 :: down 0 (h-1)

/-- Outstanding geometric equality, deliberately exposed as a proposition;
    neither the length/count theorem nor finite examples assert this. -/
def AllHeightReplay : Prop :=
  ∀ h : Nat, replay (seed (h+3)) (word (h+2)) = some (near (h+2))

theorem repeatLength (n : Nat) : (repeatedPair n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (repeatedPair n.succ).length = 2 * n.succ
    simp [repeatedPair, List.replicate_succ]
    simp [repeatedPair] at ih
    omega

theorem downLength (e n : Nat) : (down e n).length = n*n+2*n*(e+1) := by
  induction n generalizing e with
  | zero => simp [down]
  | succ n ih =>
    simp [down, repeatLength, ih, Nat.mul_add, Nat.add_mul]
    omega

theorem wordLength (h : Nat) (hp : 0 < h) : (word h).length = h*h := by
  obtain ⟨n,rfl⟩ : ∃ n, h = n+1 := ⟨h-1, by omega⟩
  simp [word,downLength,Nat.add_mul,Nat.mul_add]
  omega

theorem fromSeedOfReplay (h : Nat)
    (r : replay (seed (h+3)) (word (h+2)) = some (near (h+2))) :
    FromSeed (h+3) (near (h+2)) :=
  ⟨word (h+2), replay_sound r⟩

set_option maxRecDepth 5000 in
example : replay (seed 3) (word 2) = some (near 2) := by decide

set_option maxRecDepth 5000 in
example : replay (seed 4) (word 3) = some (near 3) := by decide

set_option maxRecDepth 8000 in
example : replay (seed 5) (word 4) = some (near 4) := by decide

#print axioms wordLength
#print axioms fromSeedOfReplay
end NearGeneratedRoute
