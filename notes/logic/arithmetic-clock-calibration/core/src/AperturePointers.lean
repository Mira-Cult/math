import ApertureBatch
namespace Aperture.Batch
open Tree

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

def diagonal : Codec :=
  ⟨encode,fun n => (decode n).1,fun n => (decode n).2,
    fun i j => by simp [decoded],fun i j => by simp [decoded],encoded⟩

-- Three successive replies versus a root followed by two sibling reads.
def chain : Nat → Tree Nat
  | 0 => .leaf
  | n+1 => .node fun _ => chain n

def fork (f : Oracle) := (f (f 0 + 1) + f (f 0 + 2)) % 2

def pairRounds : Tree Oracle := .node fun _ => .node fun _ => .leaf

theorem forkUpper : Solves fork [] (fun _ => 0) pairRounds := by
  refine .round [0] _ (fun _ _ _ => rfl) (fun g => ?_)
  refine .round [g 0 + 1,g 0 + 2] _ (fun _ _ _ => rfl) (fun h => ?_)
  refine .done ((h (g 0 + 1) + h (g 0 + 2)) % 2) ?_
  intro f ef
  have e := ef 0 (by simp)
  have l := ef (g 0 + 1) (by simp)
  have r := ef (g 0 + 2) (by simp)
  simp [extend] at e l r
  simp [fork,← e,← l,← r]

theorem forkVaries (B : History) :
    ∃ f g, Agrees B f g ∧ fork f ≠ fork g := by
  obtain ⟨j,new⟩ := fresh diagonal B 0
  let n := diagonal.pair 0 j
  let f : Oracle := fun i => if i = 0 then n else 0
  let g : Oracle := fun i => if i = n+1 then 1 else f i
  refine ⟨f,g,?_,?_⟩
  · intro i hi
    have : i ≠ n+1 := by intro e; subst i; exact new hi
    simp [g,this]
  · simp [fork,g,f]

theorem forkLower (t : Tree Oracle) (h : Solves fork [] (fun _ => 0) t) :
    chain 2 ≼ t := by
  cases h with
  | done v ok =>
    obtain ⟨f,g,_,ne⟩ := forkVaries []
    exact False.elim (ne ((ok f (by simp [Agrees])).trans (ok g (by simp [Agrees])).symm))
  | round B next _ cont =>
    obtain ⟨f,g,eq,ne⟩ := forkVaries B
    intro _
    refine ⟨f,?_⟩
    have sol := cont f
    generalize next f = t at sol ⊢
    cases sol with
    | done v ok =>
      apply False.elim
      apply ne
      exact (ok f (by simp [Agrees,extend])).trans (ok g (by simpa [Agrees,extend] using eq)).symm
    | round => exact fun _ => ⟨fun _ => 0,True.intro⟩

theorem contrast :
    Optimal (path diagonal (bit diagonal) (chain 3) 0 0) (chain 3) ∧
    Optimal fork (chain 2) ∧ ¬ (chain 3 ≼ chain 2) :=
  ⟨optimalBit _ _,⟨⟨_,forkUpper,fun _ => ⟨0,fun _ => ⟨0,True.intro⟩⟩⟩,forkLower⟩,
   strict (fun _ : Nat => chain 2) 0⟩

#print axioms contrast
end Aperture.Batch
