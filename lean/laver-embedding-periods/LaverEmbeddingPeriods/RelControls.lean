import LaverEmbeddingPeriods.RelReflect

/-! Differential controls for the finite relation certificate. The
first two work over arbitrary real ambient objects under the premises,
not just an artificial finite interpretation. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces.Binary.Controls
universe u v
variable {V : Type u} {Index : Type v} {m : Rel V} {d : V → V → V}
    {A D x y t : V} {L : Index → V}

/-- The mutant dropped the diagonal restriction on the middle test. -/
def loose (p : Expr) : Expr :=
  .node .comp (.node .swap (.base .snd) (.base .snd)) (.node .comp p (.base .snd))

theorem diagonal_needed (wf : WellFounded m) (dbl : Double m d)
    (pa : Paired m d A) (xa : m x A) (ya : m y A) (ne : x≠y) (ta : m t A) :
    let p := negate (.base .eq)
    eval m d A (loose p) t t ∧ ¬ eval m d A (someOver p) t t := by
  refine ⟨⟨_,pa _ _ xa ta,⟨x,xa,rfl⟩,_,pa _ _ ya ta,?_,⟨y,ya,rfl⟩⟩,?_⟩
  · intro eq
    exact False.elim (ne (pair_inj dbl eq).1)
  · intro h
    obtain ⟨z,_,w⟩ := (someOver_code pa ta _).mp h
    exact (negate_code wf _).mp w rfl

/-- If a link only had to point to some node in T, with no strict
membership descent, a one-node cycle could assert P=P∩P, Q=Q∩Q for
arbitrary P,Q. Even the two copies of the *same* structure would fail
identity. The authentic checker rejects it for every payload tag. -/
def LooseStep (m : Rel V) (d : V → V → V) (A T P Q : V) :=
  (∃ t, m (tag d t P Q) T) ∧
  OpAt m d A P P P .and ∧ OpAt m d A Q Q Q .and

theorem descent_needed (W : Layers m d D L) (wf : WellFounded m)
    (aD : m A D) (xa : m x A) :
    ∃ T P Q, m T D ∧ m P D ∧ m Q D ∧
      (∀ u v, m u T → m v T → u=v) ∧
      LooseStep m d A T P Q ∧ ¬ Matches m d A P Q id ∧
      ¬ Derives m d A A T P Q := by
  obtain ⟨P,pD,hp⟩ := low_present W aD (fun _ _ => True)
  obtain ⟨Q,qD,hq⟩ := low_present W aD (fun _ _ => False)
  let u := tag d A P Q
  have us := low_tag W aD pD qD
  have bad : ¬ Matches m d A P Q id := fun h =>
    (hq x x xa xa).mp ((h x x xa xa).mp ((hp x x xa xa).mpr True.intro))
  have self (R : V) : OpAt m d A R R R .and :=
    fun _ _ _ _ => ⟨fun z => ⟨z,z⟩,And.left⟩
  refine ⟨d u u,P,Q,W.low_double us us,pD,qD,?_,
    ⟨⟨A,(W.dbl _ _ _).mpr (Or.inl rfl)⟩,self _,self _⟩,bad,?_⟩
  · intro v w vt wt
    have eq (z : V) (zu : m z (d u u)) : z=u := ((W.dbl _ _ _).mp zu).elim id id
    exact (eq _ vt).trans (eq _ wt).symm
  · intro ok
    obtain ⟨e,l,r⟩ := ok.sound wf W.dbl
    exact bad (fun a b ha hb => (l a b ha hb).trans (r a b ha hb).symm)

/-- A single tagged set suffices for a legitimate base leaf. -/
theorem leaf_works (W : Layers m d D L) (aD : m A D) :
    ∃ T P, m T D ∧ m P D ∧ Derives m d A A T P P ∧
      (∀ u v, m u T → m v T → u=v) ∧ Matches m d A P P id := by
  obtain ⟨P,pD,hp⟩ := low_present W aD (atom m d A .mem)
  let u := tag d A P P
  have us := low_tag W aD pD pD
  have eq (z : V) (zu : m z (d u u)) : z=u := ((W.dbl _ _ _).mp zu).elim id id
  refine ⟨d u u,P,W.low_double us us,pD,⟨?_,A,(W.dbl _ _ _).mpr (Or.inl rfl)⟩,
    fun v w vt wt => (eq _ vt).trans (eq _ wt).symm,fun _ _ _ _ => Iff.rfl⟩
  exact fun v vt => ⟨A,P,P,eq _ vt,Or.inl ⟨.mem,hp,hp⟩⟩

/-- A tiny interpretation to isolate the need for pair closure. It
is not extensional set theory: its artificial pairing is constantly 7.
The direct witness is available in the singleton, but there is no
encoded pair over it. -/
theorem closure_needed :
    let r := fun x y : Nat => x<y
    let d := fun _ _ : Nat => 7
    let p := Form.ex (.eq 0 0)
    Sat r 1 (fun _ => 0) p ∧ ¬ Paired r d 1 ∧
      ¬ eval r d 1 (compile p) 0 0 := by
  refine ⟨⟨0,Nat.zero_lt_succ _,rfl⟩,?_,?_⟩
  · intro h
    exact (by decide : ¬ (7<1)) (h 0 0 (by decide) (by decide))
  · rintro ⟨z,zh,⟨a,_,eq⟩,_⟩
    change z=7 at eq
    exact (by decide : ¬ (7<1)) (eq ▸ zh)

#print axioms diagonal_needed
#print axioms descent_needed
#print axioms leaf_works
#print axioms closure_needed

end LaverCopy.Traces.Binary.Controls
