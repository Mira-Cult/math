import LaverEmbeddingPeriods.LiftSupply
import LaverEmbeddingPeriods.CutEscape

/-! Hostile semantic controls. These are not models of ZF and do not
supply any rank-embedding hypothesis. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces.Controls

inductive V
  | num : Nat → V
  | cut
  | extra

open V

def mem : Rel V
  | num i, num j => i < j
  | num _, cut => True
  | num _, extra => True
  | cut, extra => True
  | _, _ => False

theorem old (x : V) : mem x cut ↔ ∃ n, x=num n := by
  cases x with
  | num j => exact ⟨fun _ => ⟨j,rfl⟩,fun _ => True.intro⟩
  | cut | extra =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h⟩; cases h

theorem finite_step (n : Nat) :
    Adj mem cut (num n) (num (n+1)) ∧ Adj mem extra (num n) (num (n+1)) := by
  constructor
  · refine ⟨Nat.lt_succ_self _,fun z zc nz x xy => ?_⟩
    obtain ⟨j,rfl⟩ := (old _).mp zc
    cases x with
    | num k => exact Nat.lt_of_lt_of_le (show k<n+1 from xy) (show n+1≤j from nz)
    | cut | extra => cases xy
  · refine ⟨Nat.lt_succ_self _,fun z ze nz x xy => ?_⟩
    cases x with
    | num k =>
      cases z with
      | num j => exact Nat.lt_of_lt_of_le (show k<n+1 from xy) (show n+1≤j from nz)
      | cut => exact True.intro
      | extra => cases ze
    | cut | extra => cases xy

/-- All old finite points, their successors and even least-successor
comparisons survive. The missing target condition is at the new limit. -/
theorem rogue_limit :
    Discrete mem cut (num 0) ∧
    (∀ i, mem (num i) extra ∧ Adj mem extra (num i) (num (i+1))) ∧
    (∃ y, mem y extra ∧ ¬ ∃ i, y=num i) ∧ ¬ Discrete mem extra (num 0) := by
  refine ⟨?_,fun i => ⟨True.intro,(finite_step i).2⟩,
    ⟨cut,True.intro,by rintro ⟨i,h⟩; cases h⟩,?_⟩
  · intro y yc
    obtain ⟨j,rfl⟩ := (old _).mp yc
    cases j with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr ⟨num j,True.intro,(finite_step j).1⟩
  · intro disc
    rcases disc cut True.intro with eq|⟨x,_,step⟩
    · cases eq
    obtain ⟨n,rfl⟩ := (old _).mp step.1
    have h := step.2 (num (n+1)) True.intro (Nat.lt_succ_self _) (num (n+1)) True.intro
    exact Nat.lt_irrefl _ h

/-- A free slot at index zero must move to index one under ∃.
Otherwise an impossible equality becomes a self-comparison. -/
theorem stale_shift :
    let σ := triple (num 2) (num 1) (num 0)
    let p := Form.ex (.eq 0 1)
    let bad := Form.ex (.and (.mem 0 2) (.eq 0 0))
    Sat mem cut σ bad ∧ ¬ Sat mem cut σ (scope p (some 1) id) := by
  refine ⟨⟨num 0,True.intro,Nat.zero_lt_succ _,rfl⟩,?_⟩
  rintro ⟨x,_,lt,eq⟩
  change x=num 2 at eq
  subst x
  exact (by decide : ¬ (2<1)) lt

/-- Hypothetical absence of an ordinal escape is not impossible
from strict movement alone when countable boundedness fails. -/
theorem no_countable_bound : ¬ CountablyBounded mem cut := by
  intro bad
  obtain ⟨b,bc,h⟩ := bad num (fun _ => True.intro)
  obtain ⟨n,rfl⟩ := (old _).mp bc
  exact Nat.lt_irrefl n (h n)


def top : Form := .all (.imp (.mem 1 0) (.mem 0 0))

theorem top_at (k n : Nat) :
    Sat mem (num n) (fun _ => num k) top ↔ ∀ i, i < n → ¬ k < i := by
  constructor
  · intro h i hi ki
    exact Nat.lt_irrefl _ (h (num i) hi ki)
  · intro h z zn kz
    cases z with
    | num i => exact False.elim (h i zn kz)
    | cut | extra => cases zn

/-- Checking only the shared parameter 0 would accept a spurious
elementary inclusion of 2 into 3. Parameter 1 rejects it in the
actual quantified block, without appealing to any structure axioms. -/
theorem restricted_parameters :
    (Sat mem (num 2) (fun _ => num 0) top ↔ Sat mem (num 3) (fun _ => num 0) top) ∧
    ¬ Sat mem cut (triple (num 2) (num 3) (num 0))
      (block false false 1 0 (body false 1 top)) := by
  constructor
  · rw [top_at,top_at]
    exact ⟨fun h => False.elim (h 1 (by decide) (by decide)),
      fun h => False.elim (h 1 (by decide) (by decide))⟩
  · intro h
    let σ := triple (num 2) (num 3) (num 0)
    let τ := push (num 1) (push (num 1) σ)
    have tr : Transitive mem cut := by
      intro x xc z zx
      obtain ⟨j,rfl⟩ := (old x).mp xc
      cases z with
      | num => exact True.intro
      | cut | extra => cases zx
    have premise : Sat mem cut τ (body false 1 top) :=
      h (num 1) True.intro (num 1) True.intro
        (by decide : 1<2) (by decide : 1<3) rfl
    have slot : layout τ 1 (num 2) (num 3) (num 0) := ⟨rfl,rfl,rfl⟩
    have k := (body_code tr (A:=num 2) (B:=num 3) True.intro True.intro slot false top).mp premise
    simp only [Nat.mod_one] at k
    change Sat mem (num 2) (fun _ => num 1) top ↔
      Sat mem (num 3) (fun _ => num 1) top at k
    rw [top_at,top_at] at k
    exact (k.mp (by intro i hi; omega)) 2 (by decide) (by decide)

#print axioms restricted_parameters

#print axioms finite_step
#print axioms rogue_limit
#print axioms stale_shift
#print axioms no_countable_bound

end LaverCopy.Traces.Controls
