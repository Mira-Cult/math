import PABoxes
/-! External verification of the displayed local guard, for each strict
linear PR index order. No well-foundedness assumption is used here. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib

open Aperture.Bridge Coeff
namespace Code

def GoodAt (r : PR 2) (x : Nat) :=
  (∃ a, agree r a x x ∧ ∀ v, agree r a x v → ∀ w, earlier r w v → agree r a x w) ∧
  ∀ a, (∃ d, atIndex x a = d) ∧ ∀ z, agree r a z x → ∀ d, atIndex x a = d →
    (∀ w, earlier r w x → agree r a z w → ∃ t, t < d ∧ atIndex w a = t) ∨
    ∃ b, Old r b a ∧ agree r b x x ∧ ∀ v, agree r b x v →
      agree r a z v ∧ ∀ w, earlier r w v → agree r a z w →
        agree r b x w ∨ ∃ t, t < d ∧ atIndex w a = t

theorem formula (r : PR 2) (o : Bool) (h : matchesAxis r o) (ρ : Env) :
    (edge (chart r o)).holds ρ ↔ GoodAt r (ρ 1) ∧ earlier r (ρ 0) (ρ 1) := by
  change atCode r o ρ (Edge (V 0) (V 1)) ↔ _
  simp (config := {decide := true}) only
    [Edge,Good,Top,Policy,Branch,Child,Nest,Bottom,Lower,
     at_yes,at_either,at_all,at_some,at_arr,at_lt,at_B,at_C,at_R,at_A _ _ h,
     Env.update,ite_true,ite_false,GoodAt]

structure Linear (r : PR 2) : Prop where
  ne : ∀ i, ¬ Old r i i
  trans : ∀ ⦃i j k⦄, Old r i j → Old r j k → Old r i k
  order : ∀ i j, Old r i j ∨ i=j ∨ Old r j i

theorem ltLinear : Linear natLT where
  ne := fun _ h => Nat.lt_irrefl _ ((runNat ..).mp h)
  trans := fun _ _ _ h q => (runNat ..).mpr (Nat.lt_trans ((runNat ..).mp h) ((runNat ..).mp q))
  order := fun i j => by simp only [Old,runNat]; omega

theorem maximum {r : PR 2} (u : Linear r) (p : Nat → Prop) (bound : Nat) :
    (∀ i, i < bound → ¬p i) ∨
    ∃ i, p i ∧ ∀ j, j < bound → Old r i j → ¬p j := by
  induction bound with
  | zero => exact .inl fun _ h => (Nat.not_lt_zero _ h).elim
  | succ n l =>
    by_cases a : p n
    · have k (q : ∀ j, j < n → Old r n j → ¬p j) :
          ∃ i, p i ∧ ∀ j, j < n+1 → Old r i j → ¬p j := by
        refine ⟨n,a,fun j h s => q j ?_ s⟩
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) (by rintro rfl; exact u.ne _ s)
      right
      rcases l with z|⟨i,m,b⟩
      · exact k (fun j h _ => z j h)
      by_cases t : Old r i n
      · exact k (fun j h v => b j h (u.trans t v))
      refine ⟨i,m,fun j h q => ?_⟩
      by_cases w : j=n
      · subst j; contradiction
      exact b _ (by omega) q
    rcases l with z|⟨i,m,b⟩
    · left
      intro j h
      by_cases w : j=n
      · exact w.symm ▸ a
      exact z _ (by omega)
    right
    refine ⟨i,m,fun j h q => ?_⟩
    by_cases w : j=n
    · exact w.symm ▸ a
    exact b _ (by omega) q

variable {r : PR 2} (u : Linear r)
include u

theorem support (x : Nat) : ∃ a, ∀ i, Old r a i → atIndex x i = 0 := by
  rcases maximum u (fun i => atIndex x i ≠ 0) x with e|⟨a,_,q⟩
  · exact ⟨0,fun i _ => if t : i<x then Classical.byContradiction (e i t) else Coeff.finite (by omega)⟩
  exact ⟨a,fun i s => if t : i<x then Classical.byContradiction (q i t s) else Coeff.finite (by omega)⟩

theorem lower (x a : Nat) :
    (∀ i, Old r i a → atIndex x i = 0) ∨
    ∃ b, Old r b a ∧ ∀ i, Old r b i → Old r i a → atIndex x i = 0 := by
  rcases maximum u (fun i => Old r i a ∧ atIndex x i ≠ 0) x with e|⟨b,h,q⟩
  · left
    intro i s
    by_cases p : i<x
    · exact Classical.byContradiction (fun h => e _ p ⟨s,h⟩)
    exact Coeff.finite (by omega)
  right
  refine ⟨b,h.1,fun i v s => ?_⟩
  by_cases p : i<x
  · exact Classical.byContradiction (fun h => q i p v ⟨s,h⟩)
  exact Coeff.finite (by omega)

theorem good (x : Nat) : GoodAt r x := by
  constructor
  · obtain ⟨a,z⟩ := support u x
    refine ⟨a,fun _ _ => rfl,?_⟩
    rintro v e w ⟨i,d,q⟩ j l
    have ij : Old r i j := by
      rcases u.order i a with h|rfl|h
      · exact u.trans h l
      · exact l
      rw [←e i h,z i h] at d
      omega
    exact (e _ l).trans (q _ ij).symm
  intro a
  refine ⟨⟨_,rfl⟩,?_⟩
  rintro z hz _ rfl
  have hit {v w i : Nat} (ev : agree r a z v) (ew : agree r a z w)
      (d : atIndex w i < atIndex v i) : Old r i a ∨ i=a := by
    rcases u.order i a with h|e|h
    · exact .inl h
    · exact .inr e
    rw [←ev i h,←ew i h] at d
    omega
  rcases lower u x a with none|⟨b,ba,gap⟩
  · left
    rintro w ⟨i,d,_⟩ h
    rcases hit hz h d with ia|rfl
    · rw [none i ia] at d
      omega
    exact ⟨_,d,rfl⟩
  right
  refine ⟨b,ba,fun _ _ => rfl,?_⟩
  intro v ev
  have parent : agree r a z v := fun j l => (hz j l).trans (ev j (u.trans ba l))
  refine ⟨parent,?_⟩
  rintro w ⟨i,d,q⟩ hw
  rcases hit parent hw d with ia|rfl
  · left
    intro j h
    have ij : Old r i j := by
      rcases u.order i b with t|rfl|t
      · exact u.trans t h
      · exact h
      rw [←ev i t,gap i t ia] at d
      omega
    exact (ev _ h).trans (q _ ij).symm
  · rw [←ev _ ba] at d
    exact .inr ⟨_,d,rfl⟩

theorem exactEdge (o : Bool) (h : matchesAxis r o) (ρ : Env) :
    (edge (chart r o)).holds ρ ↔ earlier r (ρ 0) (ρ 1) := by
  rw [formula _ _ h,and_iff_right (good u _)]

theorem exactBit (o : Bool) (h : matchesAxis r o) (ρ : Env) :
    (edge (chart r o)).holds ρ ↔ test (liftOrder r) (ρ 0) (ρ 1) = 1 := by
  rw [exactEdge u o h,←comparison]
  rcases bit r (ρ 0) (ρ 1) with g|g <;> simp [g]


theorem ordered : Linear (liftOrder r) := by
  constructor
  · intro i s
    obtain ⟨_,d,_⟩ := (comparison ..).mp s
    omega
  · intro x y z l h
    obtain ⟨i,p,e⟩ := (comparison ..).mp l
    obtain ⟨j,q,f⟩ := (comparison ..).mp h
    apply (comparison ..).mpr
    rcases u.order i j with t|rfl|t
    · refine ⟨j,?_,fun a ja => (e a (u.trans t ja)).trans (f a ja)⟩
      rw [e j t]; exact q
    · exact ⟨_,Nat.lt_trans p q,fun a ia => (e a ia).trans (f a ia)⟩
    · refine ⟨i,?_,fun a ia => (e a ia).trans (f a (u.trans t ia))⟩
      rw [← f i t]; exact p
  intro x y
  rcases maximum u (fun i => atIndex x i ≠ atIndex y i) (x+y) with all|⟨i,d,e⟩
  · right; left; apply unique
    intro j
    by_cases lt : j < x+y
    · exact Classical.byContradiction (all _ lt)
    exact (Coeff.finite (by omega)).trans (Coeff.finite (by omega)).symm
  have m : agree r i x y := by
    intro j ij
    by_cases lt : j < x+y
    · exact Classical.byContradiction (e j lt ij)
    exact (Coeff.finite (by omega)).trans (Coeff.finite (by omega)).symm
  rcases Nat.lt_or_gt_of_ne d with t|t
  · exact .inl ((comparison ..).mpr ⟨_,t,m⟩)
  · exact .inr (.inr ((comparison ..).mpr ⟨_,t,fun j h => (m j h).symm⟩))

omit u in
theorem matchesNat : matchesAxis natLT true := fun _ _ _ => runNat .. 

def omegaEdge : PA.Form := edge (chart natLT true)
def omegaToOmega : PR 2 := liftOrder natLT

def positive : Cert (TI omegaEdge) := natural (chart natLT true) rfl

omit u in
theorem omegaTruth (ρ : Env) :
    omegaEdge.holds ρ ↔ test omegaToOmega (ρ 0) (ρ 1) = 1 :=
  exactBit ltLinear _ matchesNat _

omit u in
theorem omegaDirected (ρ : Env) :
    Directed (fun y x => decide (test omegaToOmega y x = 1)) omegaEdge ρ := by
  intro x y h
  rw [omegaTruth]
  exact of_decide_eq_true h

omit u in
theorem source : Derives (TI omegaEdge) := certificate.mp ⟨positive⟩

omit u in
theorem wf : WellFounded (fun y x => test omegaToOmega y x = 1) := by
  have q := noDescent source (omegaDirected (fun _ => 0))
  simpa using q

#print axioms positive
#print axioms omegaTruth
#print axioms wf

end Code
end PALogic.Spec.PA.Unary.Fib
