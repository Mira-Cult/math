import NativeCompileLocalStair
import NativeIntrinsicStairQuotient

/-! Actual tree-to-algebra chart specialization. The successor stream is
fair repetition of the given tree's immediate children, not a rank guess. -/
namespace NativeGraphSource
open Aperture NativeLazyReceipt NativeLazyReceipt.Semantic NativeFiniteActorLD

/-- The same diagonal orientation as the numerical Batch.decode. -/
def batchDecode : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 => match batchDecode n with
      | (0,j) => (j+1,0)
      | (i+1,j) => (i,j+1)

theorem diagSwap (i : Nat) : batchDecode i = ((diagPair i).2,(diagPair i).1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [batchDecode,ih,diagPair]
    cases h : diagPair i with
    | mk a b => cases b <;> simp

def edge (p q : Tree Nat) : Prop :=
  ∃ f : Nat → Tree Nat, q = .node f ∧ ∃ i, p = f i

theorem edgeWF : WellFounded edge := by
  constructor
  intro q
  induction q with
  | leaf =>
    constructor
    intro p e
    obtain ⟨f,h,_⟩ := e
    cases h
  | node f ih =>
    constructor
    intro p h
    obtain ⟨g,e,i,rfl⟩ := h
    cases e
    exact ih i

def active : Tree Nat → Bool
  | .leaf => false
  | .node _ => true

def next : Tree Nat → Nat → Tree Nat
  | .leaf, _ => .leaf
  | .node f, i => f (batchDecode i).2

def source : SourceGraph (Tree Nat) where
  edge := edge
  wf := edgeWF
  active := active
  next := next
  step := by
    intro q h i
    cases q with
    | leaf => contradiction
    | node f => exact ⟨f,rfl,(batchDecode i).2,rfl⟩
  fair := by
    intro q p h start
    obtain ⟨f,rfl,i,rfl⟩ := h
    obtain ⟨j,hj⟩ := diagPair_surj i start
    have hs := diagPair_sum j
    rw [hj] at hs
    refine ⟨j,by simp at hs; omega,?_⟩
    simp [next,diagSwap,hj]
  stop := by
    intro q h p e
    obtain ⟨f,rfl,i,rfl⟩ := e
    contradiction

/-- The existing compiler yields a genuine intrinsic staircase for every
actual physical graph tree; fair repetition preserves the same children. -/
noncomputable def chart (T : Tree Nat) := Compile.compute source T CompileCanary.seed

theorem chartStair (T : Tree Nat) : LocalStair (chart T).board.good :=
  allCompiledStair source T

#print axioms diagSwap
#print axioms edgeWF
#print axioms source
#print axioms chartStair
end NativeGraphSource
