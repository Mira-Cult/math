import PACutVector
/-! Exact source spectrum. Removing gaps in a bounded increasing map
uses classical choice. This step is separate from producing cut certificates. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib.Spectrum
open BeeperPA.Ordinal Aperture.Bridge Chart Powers

variable {r : PR 2} {a b : E0}

def Grows (r : PR 2) (f : Nat → E0) : Prop :=
  ∀ i j, Code.Old r i j → f i < f j

theorem compress (h : ∃ f, Grows r f) :
    ∃ f, Grows r f ∧ ∀ g, Grows r g → ∀ i, ¬ g i < f i := by
  let P (i : Nat) (v : E0) := ∃ g, Grows r g ∧ g i = v
  have u (i : Nat) : ∃ v, P i v := by
    obtain ⟨g,l⟩ := h
    exact ⟨g i,g,l,rfl⟩
  let f (i) := Classical.choose (least _ (u i))
  have m (i) : P i (f i) ∧ ∀ v, P i v → ¬ v < f i :=
    Classical.choose_spec (least _ (u i))
  have lo (g) (p : Grows r g) (i) : ¬ g i < f i :=
    (m i).2 _ ⟨g,p,rfl⟩
  refine ⟨f,fun i j l => ?_,lo⟩
  obtain ⟨g,p,e⟩ := (m j).1
  rw [←e]
  exact atMost (lo g p i) (p i j l)

theorem continuous {f : Nat → E0} (s : Grows r f)
    (m : ∀ g, Grows r g → ∀ i, ¬ g i < f i)
    {j : Nat} (small : a < f j) :
    ∃ i, f i = a := by
  apply Classical.byContradiction
  intro no
  obtain ⟨_,⟨y,rfl,u⟩,leastY⟩ := least (fun e => ∃ i, f i = e ∧ a < e)
    ⟨f j,j,rfl,small⟩
  let g (i) := if i=y then a else f i
  have ok : Grows r g := by
    intro i k l
    have v := s i k l
    by_cases e : k=y
    · subst k
      have n : i≠y := by rintro rfl; exact E0.lt_irrefl _ v
      simp only [g,n,↓reduceIte]
      rcases E0.lt_trichotomy (f i) a with z|z|z
      · exact z
      · exact (no ⟨i,z⟩).elim
      exact (leastY _ ⟨i,rfl,z⟩ v).elim
    simp only [g,e,↓reduceIte]
    split
    · next w => subst i;exact E0.lt_trans u v
    exact v
  exact m g ok y (by simpa [g] using u)

theorem collapse (lin : Code.Linear r) {g : Nat → E0}
    (t : ∀ i, g i < b) (s : Grows r g) :
    ∃ a, a ≤ b ∧ Nonempty (Sheet r a) := by
  obtain ⟨f,h,minimal⟩ := compress ⟨g,s⟩
  have bound (i) : f i < b := atMost (minimal g s i) (t i)
  have omitted : ¬ ∃ i, f i = b := by
    rintro ⟨i,rfl⟩
    exact E0.lt_irrefl _ (bound i)
  obtain ⟨a,miss,m⟩ := least (fun a => ¬ ∃ i, f i = a) ⟨b,omitted⟩
  have le : a ≤ b := by
    rcases E0.lt_trichotomy a b with e|e|e
    · exact E0.le_iff_lt_or_eq.mpr (.inl e)
    · exact E0.le_iff_lt_or_eq.mpr (.inr e)
    exact (m _ omitted e).elim
  have lt (i) : f i < a := by
    rcases E0.lt_trichotomy (f i) a with e|e|e
    · exact e
    · exact (miss ⟨i,e⟩).elim
    exact (miss (continuous h minimal e)).elim
  refine ⟨a,le,⟨⟨f,lt,fun e v => Classical.byContradiction (fun w => m e w v),
    fun i j => ⟨h i j,fun v => ?_⟩⟩⟩⟩
  rcases lin.order i j with x|x|x
  · exact x
  · subst i;exact (E0.lt_irrefl _ v).elim
  exact (E0.lt_asymm v (h _ _ x)).elim

theorem notSmaller (u : Sheet r a) (v : Sheet r b) : ¬ a < b := by
  intro l
  have g (t) : ∃ i, t < b → v.label i = t := by
    by_cases h : t < b
    · obtain ⟨i,c⟩ := v.onto _ h;exact ⟨i,fun _ => c⟩
    exact ⟨0,fun r => (h r).elim⟩
  refine boundedFence (E:=ladder r) u.bound (fun i j h =>
    (u.order _ _).mp ((liftOld ..).mp h)) ⟨fun e => Classical.choose (g e),?_⟩
  intro x y u h
  have yb : y < b := by
    rcases E0.le_iff_lt_or_eq.mp h with z|rfl
    · exact E0.lt_trans z l
    exact l
  apply (liftOld ..).mpr
  rw [v.order,Classical.choose_spec (g _) yb,Classical.choose_spec (g _) (E0.lt_trans u yb)]
  exact u

theorem unique (u : Sheet r a) (v : Sheet r b) : a=b := by
  rcases E0.lt_trichotomy a b with p|p|p
  · exact (notSmaller u v p).elim
  · exact p
  exact (notSmaller v u p).elim

theorem tooMany (n : Nat) (f : Nat → Nat) (b : ∀ i, f i < n)
    (k : ∀ i j, f i = f j → i=j) : False := by
  induction n generalizing f with
  | zero => exact Nat.not_lt_zero _ (b 0)
  | succ n ih =>
    by_cases u : ∃ i, f i = n
    · obtain ⟨p,e⟩ := u
      refine ih (fun i => f (i+p+1)) (fun i => ?_) (fun i j h => ?_)
      · have q : f (i+p+1) ≠ n := fun g => by have := k _ _ (g.trans e.symm);omega
        have := b (i+p+1);omega
      · have := k _ _ h;omega
    exact ih f (fun i => by have := b i;have : f i ≠ n := fun h => u ⟨i,h⟩;omega) k

theorem notFinite (lin : Code.Linear r) (s : Sheet r a) : E0.omega ≤ a := by
  rcases E0.lt_trichotomy E0.omega a with h|h|h
  · exact E0.le_iff_lt_or_eq.mpr (.inl h)
  · exact E0.le_iff_lt_or_eq.mpr (.inr h)
  obtain ⟨n,k⟩ := first.onto a h
  have p (i) := first.onto (s.label i) (E0.lt_trans (s.bound i) h)
  let f (i) := Classical.choose (p i)
  have q (i) : first.label (f i) = s.label i := Classical.choose_spec (p i)
  refine (tooMany n f (fun i => ?_) (fun i j u => ?_)).elim
  · apply (naturalLabel _ _).mpr
    change first.label (f i) < first.label n
    rw [q,k];exact s.bound i
  · exact sameLabel lin s ((q i).symm.trans ((congrArg first.label u).trans (q j)))

theorem exactSource {e : PA.Form} (p : Cert (TI e)) (lin : Code.Linear r)
    (w : ∀ ρ : Env, e.holds ρ ↔ Code.Old r (ρ 0) (ρ 1)) :
    ∃ a : E0, E0.omega ≤ a ∧ a ≤ E0.tau (allowance p + 4) ∧ Nonempty (Sheet r a) := by
  have d : Directed (ladder r) e (fun _ => 0) := by
    intro x y h
    rw [w]
    exact (liftOld ..).mp h
  obtain ⟨f,b,q⟩ := boundedOf p d
  obtain ⟨a,l,⟨u⟩⟩ := collapse lin b (fun i j k => q _ _ ((liftOld ..).mpr k))
  exact ⟨a,notFinite lin u,l,⟨u⟩⟩

theorem classified (u : Source r) :
    ∃ a : E0, E0.omega ≤ a ∧ Nonempty (Sheet r a) ∧
      ∀ b, Nonempty (Sheet r b) → b=a := by
  obtain ⟨l,_,e,_,w,t⟩ := u
  obtain ⟨p⟩ := certificate.mpr t
  obtain ⟨a,h,_,⟨s⟩⟩ := exactSource p l w
  exact ⟨a,h,⟨s⟩,fun b ⟨z⟩ => unique z s⟩

theorem interval (a : E0) :
    (∃ r, Source r ∧ Nonempty (Sheet r a)) ↔ E0.omega ≤ a :=
  ⟨fun ⟨_,u,⟨s⟩⟩ => notFinite u.1 s,
   fun h => ⟨Section.code a,Section.accepts a,⟨Section.exactCut a h⟩⟩⟩

#print axioms exactSource
#print axioms classified
#print axioms interval

end PALogic.Spec.PA.Unary.Fib.Spectrum
