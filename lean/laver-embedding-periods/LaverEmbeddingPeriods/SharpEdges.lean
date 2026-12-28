import LaverEmbeddingPeriods.AmbientRank

/-! Why a fixed smaller infinite domain and full graph residency
matter. None of the controls asserts that a genuine rank embedding
fails. The first tests the regularity inference even for all graph
parameters; the second tests residency for an arbitrary high
transitive set, not an elementary target rank. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative
universe u
variable {V : Type u} {m : Rel V} {d : V → V → V} {H : V → V}
  {a b c S T A B x y g : V} {F : V → V}

structure Enumerates (m : Rel V) (B : V) (num : Nat → V) : Prop where
  onto : ∀ x, m x B ↔ ∃ i, x=num i
  part : ∀ i x, m x (num i) ↔ ∃ j, j<i ∧ x=num j
  inj : Function.Injective num

variable {num : Nat → V}

theorem Enumerates.smaller (e : Enumerates m B num)
    (i : Nat) (h : Total m d (num i) B g) : ∃ j, Total m d (num i) (num j) g := by
  induction i with
  | zero =>
    refine ⟨0,?_⟩
    intro x hx
    obtain ⟨k,lt,_⟩ := (e.part _ _).mp hx
    exact False.elim (Nat.not_lt_zero k lt)
  | succ i ih =>
    obtain ⟨j,prior⟩ := ih (fun x hx => by
      obtain ⟨k,lt,eq⟩ := (e.part _ _).mp hx
      exact h _ ((e.part _ _).mpr ⟨k,Nat.lt_succ_of_lt lt,eq⟩))
    obtain ⟨y,yb,last⟩ := h (num i) ((e.part _ _).mpr ⟨i,Nat.lt_succ_self i,rfl⟩)
    obtain ⟨t,rfl⟩ := (e.onto _).mp yb
    refine ⟨max j (t+1),?_⟩
    intro x hx
    obtain ⟨k,lt,rfl⟩ := (e.part _ _).mp hx
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|ki
    · exact ⟨num t,(e.part _ _).mpr
        ⟨t,Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _),rfl⟩,last⟩
    · obtain ⟨z,zj,q⟩ := prior (num k) ((e.part _ _).mpr ⟨k,ki,rfl⟩)
      obtain ⟨l,lj,eq⟩ := (e.part _ _).mp zj
      exact ⟨z,(e.part _ _).mpr ⟨l,Nat.lt_of_lt_of_le lj (Nat.le_max_left _ _),eq⟩,q⟩

theorem Enumerates.bad_shortcut (e : Enumerates m B num) (d : V → V → V) (S : V) :
    Live m B ∧ RegularIn m d S B ∧ ¬CountablyBounded m B := by
  have inside (i : Nat) := (e.onto (num i)).mpr ⟨i,rfl⟩
  refine ⟨⟨⟨_,inside 0⟩,?_⟩,?_,?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (e.onto _).mp hx
    exact ⟨_,inside (i+1),(e.part _ _).mpr ⟨i,Nat.lt_succ_self _,rfl⟩⟩
  · intro A ab g _ t
    obtain ⟨i,rfl⟩ := (e.onto _).mp ab
    obtain ⟨j,bounded⟩ := e.smaller _ t
    exact ⟨_,inside j,bounded⟩
  · intro cf
    obtain ⟨b,bb,bound⟩ := cf num inside
    obtain ⟨i,rfl⟩ := (e.onto _).mp bb
    obtain ⟨j,ji,eq⟩ := (e.part _ _).mp (bound i)
    exact Nat.ne_of_lt ji (e.inj eq.symm)

def shortMem : Rel (Option Nat)
  | some i, some j => i<j
  | some _, none => True
  | none, _ => False

theorem concrete : Enumerates shortMem none some := by
  constructor
  · intro x
    cases x with
    | none => exact ⟨fun h => False.elim h,fun ⟨_,h⟩ => by cases h⟩
    | some n => exact ⟨fun _ => ⟨n,rfl⟩,fun _ => True.intro⟩
  · intro i x
    cases x with
    | none => exact ⟨fun h => False.elim h,fun ⟨_,_,h⟩ => by cases h⟩
    | some n =>
      refine ⟨fun h => ⟨n,h,rfl⟩,?_⟩
      rintro ⟨j,ji,eq⟩
      exact (Option.some.inj eq).symm ▸ ji
  · exact fun _ _ => Option.some.inj

theorem Enumerates.ordinal (e : Enumerates m B num) : Ordinal m B := by
  constructor
  · intro x hx z zx
    obtain ⟨i,rfl⟩ := (e.onto _).mp hx
    obtain ⟨j,_,eq⟩ := (e.part _ _).mp zx
    exact (e.onto _).mpr ⟨j,eq⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (e.onto _).mp hx
    constructor
    · intro y hy z zy
      obtain ⟨j,ji,rfl⟩ := (e.part _ _).mp hy
      obtain ⟨k,kj,eq⟩ := (e.part _ _).mp zy
      exact (e.part _ _).mpr ⟨k,Nat.lt_trans kj ji,eq⟩
    · intro y hy
      obtain ⟨j,rfl⟩ := (e.onto _).mp hy
      rcases Nat.lt_trichotomy i j with ij|eq|ji
      · exact Or.inr (Or.inl ((e.part _ _).mpr ⟨i,ij,rfl⟩))
      · exact Or.inl (congrArg num eq)
      · exact Or.inr (Or.inr ((e.part _ _).mpr ⟨j,ji,rfl⟩))

theorem strict_bound_needed (d : Option Nat → Option Nat → Option Nat) (S : Option Nat) :
    Ordinal shortMem none ∧ Live shortMem none ∧ RegularIn shortMem d S none ∧ ¬CountablyBounded shortMem none :=
  ⟨concrete.ordinal,concrete.bad_shortcut d S⟩

/-- A transitive ordinal can contain x and be arbitrarily high above
it without containing the one-point identity graph. -/
theorem no_identity_in_ordinal (wf : WellFounded m) (dbl : Double m d)
    (ot : Ordinal m T) (xa : m x A) : ¬∃ g, m g T ∧ Graph m d A g id := by
  rintro ⟨g',gt,h⟩
  have pg : m (pair d x x) g' := (h x xa x).mpr rfl
  have tr := (ot.2 _ (ot.1 _ gt _ pg)).1
  have sp : m (d x x) (pair d x x) := (dbl _ _ _).mpr (Or.inl rfl)
  have xs : m x (d x x) := (dbl _ _ _).mpr (Or.inl rfl)
  have xp := tr _ sp _ xs
  have eq : x=d x x := Or.elim ((dbl _ _ _).mp xp) id id
  exact no_self wf x (show m x x from (congrArg (m x) eq).mpr xs)

#print axioms Enumerates.bad_shortcut
#print axioms strict_bound_needed
#print axioms no_identity_in_ordinal
#check strict_bound_needed
#check no_identity_in_ordinal

end LaverCopy.Traces.Cumulative
