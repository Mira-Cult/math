import ParameterFreeReaders.Accessibility

namespace ParameterFreeReaders.Accessibility

theorem existsLeast {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, m<n → ¬P m := by
  classical
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hx : ∃ m, m<n ∧ P m
    · obtain ⟨m,hm,hp⟩ := hx
      exact ih m hm hp
    · refine ⟨n,hn,?_⟩
      intro m hm hp
      exact hx ⟨m,hm,hp⟩

theorem least_unique {P : Nat → Prop} {n m : Nat}
    (hn : P n ∧ ∀ j, j<n → ¬P j) (hm : P m ∧ ∀ j, j<m → ¬P j) :
    n=m := by
  by_cases h : n<m
  · exact False.elim (hm.2 n h hn.1)
  by_cases h' : m<n
  · exact False.elim (hn.2 m h' hm.1)
  omega

/-- Numerical least-successor selection. This is a noncomputable ambient
definition for arbitrary predicates; its output is characterized
uniquely by an arithmetic least-number test with R and P as parameters.
It is not an assertion that these predicates are executable. -/
noncomputable def leastBad (R : Nat → Nat → Prop) (P : Nat → Prop)
    (x : Nat) : Nat := by
  classical
  exact if h : ∃ y, R y x ∧ ¬P y then
    Classical.choose (existsLeast h)
  else 0

theorem leastBad_spec {R : Nat → Nat → Prop} {P : Nat → Prop}
    {x : Nat} (h : ∃ y, R y x ∧ ¬P y) :
    (R (leastBad R P x) x ∧ ¬P (leastBad R P x)) ∧
      ∀ y, y<leastBad R P x → ¬(R y x ∧ ¬P y) := by
  classical
  simp only [leastBad,dite_eq_left h]
  exact Classical.choose_spec (existsLeast h)

theorem bad_has_child {R : Nat → Nat → Prop} {P : Nat → Prop}
    (closed : Closed R P) {x : Nat} (hx : ¬P x) :
    ∃ y, R y x ∧ ¬P y := by
  classical
  apply Classical.byContradiction
  intro h
  apply hx
  apply closed
  intro y hy
  apply Classical.byContradiction
  intro hP
  exact h ⟨y,hy,hP⟩

/-- One uniform path function for every root, by primitive recursion
on the length once the least-number function is fixed. -/
noncomputable def leastPath (R : Nat → Nat → Prop) (P : Nat → Prop)
    (root : Nat) : Nat → Nat
  | 0 => root
  | n+1 => leastBad R P (leastPath R P root n)

theorem leastPath_bad {R : Nat → Nat → Prop} {P : Nat → Prop}
    (closed : Closed R P) {root : Nat} (bad : ¬P root) :
    ∀ n, ¬P (leastPath R P root n) := by
  intro n
  induction n with
  | zero => exact bad
  | succ n ih => exact (leastBad_spec (bad_has_child closed ih)).1.2

theorem leastPath_step {R : Nat → Nat → Prop} {P : Nat → Prop}
    (closed : Closed R P) {root : Nat} (bad : ¬P root) :
    ∀ n, R (leastPath R P root (n+1)) (leastPath R P root n) := by
  intro n
  exact (leastBad_spec (bad_has_child closed (leastPath_bad closed bad n))).1.1

theorem leastPath_minimal {R : Nat → Nat → Prop} {P : Nat → Prop}
    (closed : Closed R P) {root : Nat} (bad : ¬P root) :
    ∀ n y, y<leastPath R P root (n+1) →
       ¬(R y (leastPath R P root n) ∧ ¬P y) := by
  intro n y hy
  exact (leastBad_spec (bad_has_child closed (leastPath_bad closed bad n))).2 y hy

/-- A least accessibility row recognizes roots with no infinite path;
the reverse direction uses the uniformly specified least-number path,
not a supplied choice of successors. -/
theorem least_iff_noPath {R : Nat → Nat → Prop} {P : Nat → Prop}
    (least : Least R P) (root : Nat) :
    P root ↔ ¬ ∃ f : Nat → Nat, f 0 = root ∧ ∀ n, R (f (n+1)) (f n) := by
  classical
  constructor
  · intro hp h
    obtain ⟨f,hf,hs⟩ := h
    exact least_excludes_path R least f hs (hf ▸ hp)
  · intro h
    apply Classical.byContradiction
    intro bad
    exact h ⟨leastPath R P root,rfl,leastPath_step least.1 bad⟩

#print axioms existsLeast
#print axioms least_unique
#print axioms leastPath_step
#print axioms leastPath_minimal
#print axioms least_iff_noPath

end ParameterFreeReaders.Accessibility
