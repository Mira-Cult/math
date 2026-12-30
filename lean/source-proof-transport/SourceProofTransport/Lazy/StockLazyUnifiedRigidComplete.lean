
import SourceProofTransport.Lazy.StockLazyUnifiedRigidCompile

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler
open StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)

theorem completeAt {R : Root} {k : Nat} {hk : 1 < k} {F : Frame}
    {p : SCode R k F} {v : Body F} (e : Emits hk p v) :
    ∃ n, ∀ m, n ≤ m → compile? hk m p = some ⟨v,e⟩ := by
  induction e with
  | thin map head body ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n+1,?_⟩
    intro m le
    cases m with
    | zero => omega
    | succ m =>
      rw [compileKnown hk _ m _ head]
      simp [withHead,h m (by omega),Option.bind_eq_bind]
  | cut well hd L R ih jh =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨n',h'⟩ := jh
    refine ⟨max n n'+1,?_⟩
    intro m le
    cases m with
    | zero => omega
    | succ m =>
      have m1 : n ≤ m := Nat.le_trans (Nat.le_max_left n n') (Nat.le_of_succ_le_succ le)
      have m2 : n' ≤ m := Nat.le_trans (Nat.le_max_right n n') (Nat.le_of_succ_le_succ le)
      rw [compileKnown hk _ m _ hd]
      simp [withHead,h m m1,h' m m2,Option.bind_eq_bind]
  | andR lookup hd L R ih jh =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨n',h'⟩ := jh
    refine ⟨max n n'+1,?_⟩
    intro m le
    cases m with
    | zero => omega
    | succ m =>
      have m1 : n ≤ m := Nat.le_trans (Nat.le_max_left n n') (Nat.le_of_succ_le_succ le)
      have m2 : n' ≤ m := Nat.le_trans (Nat.le_max_right n n') (Nat.le_of_succ_le_succ le)
      rw [compileKnown hk _ m _ hd]
      simp [withHead,h m m1,h' m m2,Option.bind_eq_bind]
  | andL q hd body ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n+1,?_⟩
    intro m le
    cases m with
    | zero => omega
    | succ m =>
      rw [compileKnown hk _ m _ hd]
      simp [withHead,h m (by omega),Option.bind_eq_bind]
  | notT q hd body ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n+1,?_⟩
    intro m le
    cases m with
    | zero => omega
    | succ m =>
      rw [compileKnown hk _ m _ hd]
      simp [withHead,h m (by omega),Option.bind_eq_bind]
  | notF q hd body ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n+1,?_⟩
    intro m le
    cases m with
    | zero => omega
    | succ m =>
      rw [compileKnown hk _ m _ hd]
      simp [withHead,h m (by omega),Option.bind_eq_bind]
  | identHead p q head =>
    refine ⟨1,?_⟩
    intro m le
    cases m with
    | zero => omega
    | succ m => rw [compileKnown hk _ m _ head]; rfl
  | identRule p q head =>
    refine ⟨1,?_⟩
    intro m le
    cases m with
    | zero => omega
    | succ m => rw [compileKnown hk _ m _ head]; rfl
  | bot p head =>
    refine ⟨1,?_⟩
    intro m le
    cases m with
    | zero => omega
    | succ m => rw [compileKnown hk _ m _ head]; rfl

#print axioms completeAt
end Aperture.Tier.RigidLazyCompiler
