import LaverEmbeddingPeriods.CriticalTop

/-! A normal fine ultrafilter on all subsets, at the ambient level.
The large-set predicates are on the full Lean function types. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative.Power
universe u v w

structure Ultra {I : Type u} (U : (I → Prop) → Prop) : Prop where
  top : U (fun _ => True)
  bot : ¬U (fun _ => False)
  up : ∀ {P Q : I → Prop}, U P → (∀ i, P i → Q i) → U Q
  meet : ∀ {P Q : I → Prop}, U P → U Q → U (fun i => P i ∧ Q i)
  alt : ∀ P, U P ∨ U (fun i => ¬P i)

namespace Ultra
variable {I : Type u} {U : (I → Prop) → Prop} {P Q : I → Prop}
    (h : Ultra U)
include h

theorem some (p : U P) : ∃ i, P i := by
  exact Classical.byContradiction (fun miss =>
    h.bot (h.up p (fun i pi => miss ⟨i,pi⟩)))

theorem opp (p : ¬U P) : U (fun i => ¬P i) :=
  (h.alt P).resolve_left p

theorem meet_iff : U (fun i => P i ∧ Q i) ↔ U P ∧ U Q :=
  ⟨fun q => ⟨h.up q (fun _ z => z.1),h.up q (fun _ z => z.2)⟩,
    fun q => h.meet q.1 q.2⟩

theorem join_iff : U (fun i => P i ∨ Q i) ↔ U P ∨ U Q := by
  constructor
  · intro q
    rcases h.alt P with p|p
    · exact Or.inl p
    · exact Or.inr (h.up (h.meet q p) (fun _ a => a.1.resolve_left a.2))
  · rintro (p|q)
    · exact h.up p (fun _ z => Or.inl z)
    · exact h.up q (fun _ z => Or.inr z)

theorem imply_iff : U (fun i => P i → Q i) ↔ (U P → U Q) := by
  constructor
  · intro q p
    exact h.up (h.meet q p) (fun _ z => z.1 z.2)
  · intro f
    rcases h.alt P with p|p
    · exact h.up (f p) (fun _ z _ => z)
    · exact h.up p (fun _ z u => False.elim (z u))

theorem bi_iff : U (fun i => P i ↔ Q i) ↔ (U P ↔ U Q) := by
  constructor
  · intro u
    exact ⟨h.imply_iff.mp (h.up u (fun _ z => z.mp)),
      h.imply_iff.mp (h.up u (fun _ z => z.mpr))⟩
  · intro u
    have f := (h.imply_iff (P:=P) (Q:=Q)).mpr u.mp
    have g := (h.imply_iff (P:=Q) (Q:=P)).mpr u.mpr
    exact h.up (h.meet f g) (fun _ z => ⟨z.1,z.2⟩)

theorem constant {q : Prop} : U (fun _ => q) ↔ q := by
  refine ⟨?_,fun t => h.up h.top (fun _ _ => t)⟩
  intro t
  obtain ⟨_,u⟩ := h.some t
  exact u

/-- The filler is used only off the set where a witness exists. -/
theorem select {X : Type v} (base : X) (R : I → X → Prop)
    (many : U (fun i => ∃ x, R i x)) :
    ∃ f : I → X, U (fun i => R i (f i)) := by
  classical
  let f := fun i => if e : ∃ x, R i x then Classical.choose e else base
  refine ⟨f,h.up many ?_⟩
  intro i e
  unfold f
  rw [dite_eq_left e]
  exact Classical.choose_spec e

theorem all_iff {X : Type v} (base : X) (R : I → X → Prop) :
    (∀ f : I → X, U (fun i => R i (f i))) ↔ U (fun i => ∀ x, R i x) := by
  constructor
  · intro q
    apply Classical.byContradiction
    intro miss
    have bad := h.up (h.opp miss) (fun _ no => Classical.not_forall.mp no)
    obtain ⟨f,hf⟩ := h.select base (fun i x => ¬R i x) bad
    exact h.bot (h.up (h.meet hf (q f)) (fun _ z => z.1 z.2))
  · intro p f
    exact h.up p (fun i z => z (f i))

theorem exists_iff {X : Type v} (base : X) (R : I → X → Prop) :
    (∃ f : I → X, U (fun i => R i (f i))) ↔ U (fun i => ∃ x, R i x) :=
  ⟨fun ⟨f,z⟩ => h.up z (fun i t => ⟨f i,t⟩),h.select base R⟩

end Ultra

variable {V : Type u} {m : Rel V} {κ τ : V}

abbrev Points (m : Rel V) (τ : V) := {x // Sub m x τ}

structure Measure (m : Rel V) (κ τ : V) (U : (Points m τ → Prop) → Prop)
    : Prop extends Ultra U where
  complete : ∀ b, m b κ → ∀ A : V → Points m τ → Prop,
    (∀ i, m i b → U (A i)) → U (fun x => ∀ i, m i b → A i x)
  fine : ∀ a, m a τ → U (fun x => m a x.val)
  normal : ∀ A : V → Points m τ → Prop,
    (∀ i, m i τ → U (A i)) → U (fun x => ∀ i, m i x.val → A i x)

variable {U : (Points m τ → Prop) → Prop}
theorem Measure.press (h : Measure m κ τ U) (P : V → Points m τ → Prop)
    (hit : U (fun x => ∃ a, m a x.val ∧ P a x)) : ∃ a, m a τ ∧ U (P a) := by
  apply Classical.byContradiction
  intro no
  have neg := h.normal (fun a x => ¬ P a x) (fun a ha =>
    h.opp (fun u => no ⟨a,ha,u⟩))
  obtain ⟨x,⟨a,ax,p⟩,reject⟩ := h.some (h.meet hit neg)
  exact reject a ax p

def Countable {I : Type v} (U : (I → Prop) → Prop) :=
  ∀ P : Nat → I → Prop, (∀ i, U (P i)) → U (fun x => ∀ i, P i x)

theorem Measure.countable (h : Measure m κ τ U)
    (wf : WellFounded m) (ok : Ordinal m κ) (un : ∃ b, m b κ ∧ Live m b) :
    Countable U := by
  obtain ⟨b,bk,live⟩ := un
  obtain ⟨f,q⟩ := live.short wf
  have inj := q.injective (ok.child bk) wf
  intro P all
  let A := fun i x => ∀ n, (f n).val=i → P n x
  have many (i : V) (_ : m i b) : U (A i) := by
    by_cases num : ∃ n, (f n).val=i
    · obtain ⟨n,rfl⟩ := num
      exact h.up (all n) (fun x px j eq => (inj eq).symm ▸ px)
    · exact h.up h.top (fun _ _ n eq => False.elim (num ⟨n,eq⟩))
  exact h.up (h.complete b bk A many) (fun _ k n => k _ (f n).property n rfl)

#print axioms Measure.press
#print axioms Measure.countable
#print axioms Ultra.all_iff
#check Measure.press

end LaverCopy.Traces.Cumulative.Power
