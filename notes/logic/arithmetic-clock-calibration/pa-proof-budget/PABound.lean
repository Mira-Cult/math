import PACut
/-! The proof-to-order upper, in the Cantor codes of BeeperPA.Ordinal.
The minimum witnesses here need not be uniformly computable. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary
open BeeperPA.Ordinal Rank

variable {E : Edge} {e : PA.Form} {ρ : Env} {w : List Nat} {Γ : Seq} {a b : E0}

/-- Every consecutive pair observed so far is a genuine edge. -/
def Live (E : Edge) (w : List Nat) :=
  ∀ i x y, w[i]? = some x → w[i+1]? = some y → E y x = true

def Residual (Γ : Seq) :=
  ∀ z ∈ Γ, z = goal ∨ ∃ i, z = G.lit true (.drop i)
def Available (E : Edge) (w : List Nat) (a : E0) :=
  ∃ Γ, Residual Γ ∧ Tagged E 0 a w Γ

theorem actual (p : Tagged E 0 a w Γ) (r : Residual Γ) (l : Live E w) (x : Nat) :
    ∃ b, b < a ∧ Available E (w++[x]) b := by
  induction p with
  | win z k =>
    rcases r _ z with u|⟨i,u⟩
    · cases u
    cases u
    obtain ⟨s,t,h,j,d⟩ := k
    rw [l i _ _ h j] at d
    cases d
  | @step a w Γ op enabled g decr sub ih =>
    cases op with
    | read => exact ⟨g x,decr x,Γ,r,sub x⟩
    | alt p q =>
      rcases r (.pair false p q) enabled with u|⟨_,u⟩ <;> cases u
    | meet p q =>
      rcases r (.pair true p q) enabled with u|⟨_,u⟩ <;> cases u
    | every f =>
      rcases r (.quant true f) enabled with u|⟨_,u⟩ <;> cases u
    | cut p =>
      obtain ⟨n,h,_⟩ := enabled
      exact (Nat.not_lt_zero _ h).elim
    | choose f i =>
      rcases r (.quant false f) enabled with u|⟨_,u⟩
      · unfold goal at u
        cases u
        have ok : Residual (.lit true (.drop i)::Γ) := by
          intro z e
          rcases List.mem_cons.mp e with rfl|e
          · exact .inr ⟨i,rfl⟩
          · exact r _ e
        obtain ⟨b,h,v⟩ := ih 0 ok l
        exact ⟨b,E0.lt_trans h (decr 0),v⟩
      · cases u

theorem outside (l : ¬Live E w) : Available E w 0 := by
  unfold Live at l
  obtain ⟨i,g⟩ := Classical.not_forall.mp l
  obtain ⟨x,g⟩ := Classical.not_forall.mp g
  obtain ⟨y,g⟩ := Classical.not_forall.mp g
  have h : w[i]? = some x := Classical.byContradiction fun k => g fun z => (k z).elim
  have j : w[i+1]? = some y := Classical.byContradiction fun k => g fun _ z => (k z).elim
  have b : E y x ≠ true := fun z => g fun _ _ => z
  refine ⟨[.lit true (.drop i)],?_,.win List.mem_cons_self ⟨x,y,h,j,by simp [b]⟩⟩
  intro z t
  exact .inr ⟨i,List.mem_singleton.mp t⟩

theorem least (P : E0 → Prop) (v : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → ¬ b < a := by
  obtain ⟨a,h⟩ := v
  induction a using E0.wf_lt.induction with
  | h a ih =>
    by_cases p : ∃ b, P b ∧ b < a
    · obtain ⟨b,u,l⟩ := p
      exact ih b l u
    · exact ⟨a,h,fun b u l => p ⟨b,u,l⟩⟩

theorem atMost (h : ¬a<b) {t : E0} (q : a<t) : b<t := by
  rcases E0.lt_trichotomy a b with lt|e|gt
  · contradiction
  · exact e ▸ q
  · exact E0.lt_trans gt q

theorem tagCeiling (n : Nat) : tag n 0 < E0.tau 3 := by
  cases n with
  | zero => rfl
  | succ n =>
    exact Rank.left _ _ (Rank.left _ _ (show RawE0.ltb RawE0.zero E0.one.val = true from rfl))

theorem high {k : Nat} (h : a < E0.tau k) (n : Nat) :
    tower n a < E0.tau (k+n) := by
  induction n generalizing a k with
  | zero => exact h
  | succ n ih =>
    rw [tower,show k+(n+1)=k+1+n by omega]
    exact ih (k:=k+1) (Rank.powStrict h)

/-- Descend on *every* actual response, including the first failing one.
An already failed prefix is terminal with label zero. -/
theorem prices (h : Derives (TI e)) (d : Directed E e ρ) :
    ∃ n, ∃ p : List Nat → E0,
      (∀ w, p w < E0.tau (n+4)) ∧
      (∀ w, Live E w → ∀ i, p (w++[i]) < p w) ∧
      (∀ w, ¬Live E w → p w = 0) := by
  obtain ⟨n,q⟩ := produce h d
  have b (w) : Available E w (tower (n+1) (tag n 0)) :=
    ⟨[goal],fun _ u => .inl (List.mem_singleton.mp u),q w⟩
  have k (w) := least (Available E w) ⟨_,b w⟩
  let p (w) := Classical.choose (k w)
  have m (w) : Available E w (p w) ∧ ∀ t, Available E w t → ¬ t < p w :=
    Classical.choose_spec (k w)
  refine ⟨n,p,?_,?_,?_⟩
  · intro w
    refine atMost ((m w).2 _ (b w)) ?_
    simpa only [show 3+(n+1)=n+4 by omega] using high (tagCeiling n) (n+1)
  · intro w l i
    obtain ⟨Γ,r,t⟩ := (m w).1
    obtain ⟨u,z,v⟩ := actual t r l i
    exact atMost ((m _).2 u v) z
  · intro w u
    exact (E0.le_iff_lt_or_eq.mp (E0.zero_le (p w))).resolve_left
      ((m w).2 _ (outside u)) |>.symm

theorem oneLive (E : Edge) (x : Nat) : Live E [x] := by
  intro i a b _ h
  have l := (List.getElem?_eq_some_iff.mp h).choose
  simp at l

theorem snoc {v : List Nat} {x y : Nat} (p : Live E (v++[x])) (q : E y x = true) :
    Live E (v++[x]++[y]) := by
  intro i a b e f
  have t := (List.getElem?_eq_some_iff.mp f).choose
  simp only [List.length_append,List.length_cons,List.length_nil] at t
  by_cases h : i<v.length
  · rw [List.getElem?_append_left (by simp;omega : i<(v++[x]).length)] at e
    rw [List.getElem?_append_left (by simp;omega : i+1<(v++[x]).length)] at f
    exact p _ _ _ e f
  · have he : i=v.length := by omega
    subst i
    rw [List.getElem?_append_left (by simp : v.length<(v++[x]).length),
      List.getElem?_append_right (Nat.le_refl _)] at e
    rw [List.getElem?_append_right (by simp : (v++[x]).length ≤ v.length+1)] at f
    simp at e f
    rw [←e,←f];exact q

/-- Use the least price of a live prefix ending at x. No arbitrary
minimum ordinal above an unverified comparison occurs. -/
theorem bounded (h : Derives (TI e)) (d : Directed E e ρ) :
    ∃ n, ∃ f : Nat → E0, (∀ x, f x < E0.tau (n+4)) ∧
      (∀ y x, E y x = true → f y < f x) := by
  obtain ⟨n,p,t,s,_⟩ := prices h d
  let P (x : Nat) (a : E0) := ∃ v, Live E (v++[x]) ∧ a=p (v++[x])
  have ex (x) := least (P x) ⟨_,[],oneLive E x,rfl⟩
  let f (x) := Classical.choose (ex x)
  have m (x) : P x (f x) ∧ ∀ b, P x b → ¬ b < f x := Classical.choose_spec (ex x)
  refine ⟨n,f,?_,?_⟩
  · intro x
    obtain ⟨v,_,l⟩ := (m x).1
    exact l.symm ▸ t (v++[x])
  · intro y x r
    obtain ⟨v,u,l⟩ := (m x).1
    rw [l]
    exact atMost ((m y).2 _ ⟨_,snoc u r,rfl⟩) (s _ u y)

/-- No linearity is required for accessibility. -/
theorem noDescent (h : Derives (TI e)) (d : Directed E e ρ) :
    WellFounded (fun y x => E y x = true) := by
  obtain ⟨_,f,_,s⟩ := bounded h d
  exact Subrelation.wf (fun {y x} u => s y x u) (InvImage.wf f E0.wf_lt)

end PALogic.Spec.PA.Unary

#print axioms PALogic.Spec.PA.Unary.prices
#print axioms PALogic.Spec.PA.Unary.bounded
#print axioms PALogic.Spec.PA.Unary.noDescent
