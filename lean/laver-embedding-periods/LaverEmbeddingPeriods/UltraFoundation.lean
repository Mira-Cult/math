import LaverEmbeddingPeriods.UltraFilter

/-! Descend on raw representatives. Countable completeness forbids
an infinite descending sequence before taking any quotient. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative.Power
universe u v w

variable {I : Type v} {V : Type u} {m : Rel V} {d : V → V → V}
    {B M D S T x y z : V} {U : (I → Prop) → Prop}

abbrev Rep (m : Rel V) (B : V) (I : Type v) := I → Idx m B

def Below (m : Rel V) (B : V) (U : (I → Prop) → Prop) :
    Rel (Rep m B I) :=
  fun f g => U (fun i => m (f i).val (g i).val)

def Same (m : Rel V) (B : V) (U : (I → Prop) → Prop) :
    Rel (Rep m B I) :=
  fun f g => U (fun i => (f i).val=(g i).val)

theorem no_fall (wf : WellFounded m) (a : Nat → V)
    (down : ∀ i, m (a (i+1)) (a i)) : False := by
  have avoid (x : V) : ∀ i, x≠a i := by
    induction x using wf.induction with
    | h x ih =>
      rintro i rfl
      exact ih _ (down i) (i+1) rfl
  exact avoid _ 0 rfl

theorem fall_of_not_wf (bad : ¬WellFounded m) :
    ∃ r : Nat → V, ∀ i, m (r (i+1)) (r i) := by
  have seed : ∃ x, ¬ Acc m x :=
    Classical.byContradiction (fun no => bad ⟨fun x =>
      Classical.byContradiction (fun q => no ⟨x,q⟩)⟩)
  have step (x : {x // ¬ Acc m x}) : ∃ y, m y x.val ∧ ¬ Acc m y :=
    Classical.byContradiction (fun no => x.property (Acc.intro _ (fun y yx =>
      Classical.byContradiction (fun q => no ⟨y,yx,q⟩))))
  obtain ⟨s,badS⟩ := seed
  let next (x : {x // ¬ Acc m x}) : {x // ¬ Acc m x} :=
    ⟨Classical.choose (step x),(Classical.choose_spec (step x)).2⟩
  let r (n : Nat) := Nat.rec (motive:=fun _ => {x // ¬ Acc m x})
    ⟨s,badS⟩ (fun _ u => next u) n
  exact ⟨fun n => (r n).val,fun n => (Classical.choose_spec (step (r n))).1⟩

theorem well (wf : WellFounded m) (u : Ultra U) (cc : Countable U) :
    WellFounded (Below m B U) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨r,step⟩ := fall_of_not_wf bad
  obtain ⟨i,all⟩ := u.some
    (cc (fun n i => m (r (n+1) i).val (r n i).val) step)
  exact no_fall wf (fun n => (r n i).val) all

variable {f g a : Rep m B I}

theorem Same.symm (u : Ultra U) (p : Same m B U f g) :
    Same m B U g f :=
  u.up p (fun _ eq => eq.symm)

theorem Same.left (u : Ultra U) (p : Same m B U f g)
    (h : Below m B U f a) : Below m B U g a :=
  u.up (u.meet p h) (fun _ ⟨eq,q⟩ => eq ▸ q)

theorem Same.right (u : Ultra U) (p : Same m B U f g)
    (h : Below m B U a f) : Below m B U a g :=
  u.up (u.meet p h) (fun _ ⟨eq,q⟩ => eq ▸ q)

theorem lower_ext (u : Ultra U) (ext : Ext m) (tr : Transitive m B)
    (base : Idx m B) (agree : ∀ a, Below m B U a f ↔ Below m B U a g) :
    Same m B U f g := by
  have many := (u.all_iff base (fun i w => m w.val (f i).val ↔ m w.val (g i).val)).mp
    (fun a => u.bi_iff.mpr (agree a))
  refine u.up many ?_
  intro i test
  apply ext
  intro x
  exact ⟨fun p => (test ⟨x,tr _ (f i).property x p⟩).mp p,
    fun p => (test ⟨x,tr _ (g i).property x p⟩).mpr p⟩

#print axioms well
#print axioms lower_ext
#check well

end LaverCopy.Traces.Cumulative.Power
