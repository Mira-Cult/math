import L2Logic.WeakKonig
/-! The positive heap coding really describes infinite binary branches,
not just arbitrary unbounded subtrees. -/
set_option autoImplicit false
namespace L2Logic.WKL0

theorem parentMem {A : Nat→Prop} (tree : IsTree A) {k : Nat} (h : 2≤k)
    (hk : A k) : A (k/2) := by
  apply tree.2 (k/2) (by omega)
  by_cases e : k%2=0
  · left
    rw [show k/2+k/2=k by omega]
    exact hk
  · right
    rw [show k/2+k/2+1=k by omega]
    exact hk

def InLayer (n k : Nat) : Prop := 2^n≤k ∧ k<2^(n+1)

theorem layerParent {n k : Nat} (h : InLayer (n+1) k) : InLayer n (k/2) := by
  simp only [InLayer,Nat.pow_succ] at h ⊢
  omega

theorem layerExists {A : Nat→Prop} (tree : IsTree A) (unbounded : IsUnbounded A)
    (n : Nat) : ∃ k, A k ∧ InLayer n k := by
  obtain ⟨k,h,hk⟩ := unbounded (2^n)
  have aux : ∀ k, A k → 2^n≤k → ∃ j, A j ∧ InLayer n j := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk h
      by_cases small : k<2^(n+1)
      · exact ⟨k,hk,h,small⟩
      · have pos : 1≤2^n := Nat.one_le_pow n 2 (by decide)
        have large : 2≤k := by rw [Nat.pow_succ] at small; omega
        have bound : 2^n≤k/2 := by rw [Nat.pow_succ] at small; omega
        exact ih (k/2) (by omega) (parentMem tree large hk) bound
  exact aux k hk (by omega)

theorem layerUnique {A : Nat→Prop} (tree : IsTree A)
    (fork : ∀ n, ¬ (A (n+n) ∧ A (n+n+1))) :
    ∀ n x y, A x → A y → InLayer n x → InLayer n y → x=y := by
  intro n
  induction n with
  | zero =>
    intro x y _ _ hx hy
    simp [InLayer] at hx hy
    omega
  | succ n ih =>
    intro x y hx hy lx ly
    have xpos : 2≤x := by
      have p : 1≤2^n := Nat.one_le_pow n 2 (by decide)
      have h := lx.1
      rw [Nat.pow_succ] at h
      omega
    have ypos : 2≤y := by
      have p : 1≤2^n := Nat.one_le_pow n 2 (by decide)
      have h := ly.1
      rw [Nat.pow_succ] at h
      omega
    have par := ih (x/2) (y/2) (parentMem tree xpos hx) (parentMem tree ypos hy)
      (layerParent lx) (layerParent ly)
    by_cases same : x%2=y%2
    · omega
    · exfalso
      apply fork (x/2)
      by_cases e : x%2=0
      · constructor
        · rw [show x/2+x/2=x by omega]; exact hx
        · rw [show x/2+x/2+1=y by omega]; exact hy
      · constructor
        · rw [show x/2+x/2=y by omega]; exact hy
        · rw [show x/2+x/2+1=x by omega]; exact hx

theorem infinitePath {A T : Nat→Prop} (h : IsBranch A T) :
    ∃ f : Nat→Nat, f 0=1 ∧ (∀ n, f (n+1)=f n+f n ∨ f (n+1)=f n+f n+1) ∧
      ∀ n, A (f n) ∧ T (f n) := by
  classical
  let f := fun n=>Classical.choose (layerExists h.1 h.2.1 n)
  have spec (n : Nat) : A (f n) ∧ InLayer n (f n) :=
    Classical.choose_spec (layerExists h.1 h.2.1 n)
  refine ⟨f,?_,?_,fun n=>⟨(spec n).1,h.2.2.1 _ (spec n).1⟩⟩
  · have e := (spec 0).2
    simp [InLayer] at e
    omega
  · intro n
    let x := f (n+1)
    have xpos : 2≤x := by
      have p : 1≤2^n := Nat.one_le_pow n 2 (by decide)
      have e : 2^(n+1)≤x := (spec (n+1)).2.1
      rw [Nat.pow_succ] at e
      omega
    have e := layerUnique h.1 h.2.2.2 n (x/2) (f n)
      (parentMem h.1 xpos (spec (n+1)).1) (spec n).1
      (layerParent (spec (n+1)).2) (spec n).2
    change x=f n+f n ∨ x=f n+f n+1
    omega

#print axioms infinitePath
end L2Logic.WKL0
