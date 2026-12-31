import ParameterFreeReaders.Semantics

namespace ParameterFreeReaders

namespace Continuation

variable {op : Op} {A B : Candidate}

theorem lookupVar {e : List Value} {i v} (lookup : e[i]? = some v)
    (hv : A v) : Comp op A (.var i) e := by
  intro k hk
  apply Acc.intro
  intro next hs
  cases hs with
  | var h => rw [lookup] at h; cases h; exact hk v hv

theorem numeral {e : List Value} (n : Nat) : Comp op numerals (.num n) e := by
  intro k hk
  apply Acc.intro
  intro next hs
  cases hs
  exact hk _ ⟨n,rfl⟩

theorem draw {e : List Value} : Comp op numerals .draw e := by
  intro k hk
  apply Acc.intro
  intro next hs
  cases hs
  exact hk _ ⟨_,rfl⟩

theorem lambda {t e} (body : ∀ v, A v → Comp op B t (v::e)) :
    Comp op (Arrow op A B) (.lam t) e := by
  intro k hk
  apply Acc.intro
  intro next hs
  cases hs
  exact hk _ ⟨t,e,rfl,body⟩

theorem call {f v k} (hf : Arrow op A B f) (hv : A v) (hk : Good op B k) :
    Acc (Step op) (.call f v k) := by
  obtain ⟨t,e,rfl,body⟩ := hf
  apply Acc.intro
  intro next hs
  cases hs
  exact body v hv k hk

theorem application {f x e}
    (hf : Comp op (Arrow op A B) f e) (hx : Comp op A x e) :
    Comp op B (.app f x) e := by
  intro k hk
  apply Acc.intro
  intro next hs
  cases hs
  apply hf
  intro f hfv
  apply Acc.intro
  intro next hs
  cases hs
  apply hx
  intro v hv
  apply Acc.intro
  intro next hs
  cases hs
  exact call hfv hv hk

theorem generalize {F : Candidate → Candidate} {t e}
    (body : ∀ C, Comp op (F C) t e) :
    Comp op (Universal op F) (.gen t) e := by
  intro k hk
  apply Acc.intro
  intro next hs
  cases hs
  exact hk _ ⟨t,e,rfl,body⟩

theorem specialize {F : Candidate → Candidate} {t e}
    (C : Candidate) (ht : Comp op (Universal op F) t e) :
    Comp op (F C) (.spec t) e := by
  intro k hk
  apply Acc.intro
  intro next hs
  cases hs
  apply ht
  intro v hv
  obtain ⟨t',e',rfl,body⟩ := hv
  apply Acc.intro
  intro next hs
  cases hs
  exact body C k hk

/-- Numerical induction discharges the entire pending recursion loop,
including the two curried applications and all arbitrary draw branches
inside them. -/
theorem loop {f k} (hf : Arrow op numerals (Arrow op A A) f) (hk : Good op A k)
    (n i : Nat) (z : Value) (hz : A z) :
    Acc (Step op) (.loop i n z f k) := by
  induction n generalizing i z with
  | zero =>
    apply Acc.intro
    intro next hs
    cases hs
    exact hk z hz
  | succ n ih =>
    apply Acc.intro
    intro next hs
    cases hs
    apply call hf (show numerals (.num i) from ⟨i,rfl⟩)
    intro g hg
    apply Acc.intro
    intro next hs
    cases hs
    apply call hg hz
    intro w hw
    apply Acc.intro
    intro next hs
    cases hs
    exact ih (i+1) w hw

theorem recursion {n z s e}
    (hn : Comp op numerals n e) (hz : Comp op A z e)
    (hf : Comp op (Arrow op numerals (Arrow op A A)) s e) :
    Comp op A (.recur n z s) e := by
  intro k hk
  apply Acc.intro
  intro next hs
  cases hs
  apply hn
  intro v hv
  obtain ⟨m,rfl⟩ := hv
  apply Acc.intro
  intro next hs
  cases hs
  apply hz
  intro z' hz'
  apply Acc.intro
  intro next hs
  cases hs
  apply hf
  intro f hfv
  apply Acc.intro
  intro next hs
  cases hs
  exact loop hfv hk m 0 z' hz'

theorem primitive {c t u e}
    (ht : Comp op numerals t e) (hu : Comp op numerals u e) :
    Comp op numerals (.prim c t u) e := by
  intro k hk
  apply Acc.intro
  intro next hs
  cases hs
  apply ht
  intro v hv
  obtain ⟨a,rfl⟩ := hv
  apply Acc.intro
  intro next hs
  cases hs
  apply hu
  intro w hw
  obtain ⟨b,rfl⟩ := hw
  apply Acc.intro
  intro next hs
  cases hs
  exact hk _ ⟨_,rfl⟩

end Continuation

/-- The candidate/continuation fundamental lemma for the Article 6
CBV semantics: the result is accessible against every stream of
natural-number replies. The proof is an ordinary induction on the
supplied finite typing derivation. -/
theorem fundamental {Γ t a} (h : Typed Γ t a) (op : Op)
    (ρ : Assignment) (e : List Value) (he : EnvGood op ρ Γ e) :
    Comp op (interp op a ρ) t e := by
  induction h generalizing ρ e with
  | var lookup pf =>
    obtain ⟨v,hv,hval⟩ := he _ _ lookup
    exact Continuation.lookupVar hv hval
  | num => exact Continuation.numeral _
  | lam pf ht ih =>
    apply Continuation.lambda
    intro v hv
    exact ih ρ (v::e) (envCons he hv)
  | app hf hx ihf ihx =>
    exact Continuation.application (ihf ρ e he) (ihx ρ e he)
  | gen closed ht ih =>
    apply Continuation.generalize
    intro C
    exact ih (extend C ρ) e (envLift he C)
  | spec pf pfi ht ih =>
    rw [interp_instantiate]
    exact Continuation.specialize _ (ih ρ e he)
  | draw => exact Continuation.draw
  | recur hn hz hs ihn ihz ihs =>
    exact Continuation.recursion (ihn ρ e he) (ihz ρ e he) (ihs ρ e he)
  | prim ht hu iht ihu =>
    exact Continuation.primitive (iht ρ e he) (ihu ρ e he)

theorem doneGood (op : Op) (C : Candidate) : Good op C .done := by
  intro v hv
  apply Acc.intro
  intro next hs
  cases hs

/-- Ambient full-computation-tree termination for every admitted
closed reader. This does not assert the same statement in an
encoded subsystem of second-order arithmetic. -/
theorem closedReader_accessible {t a} (h : Typed [] t a) (op : Op) :
    Acc (Step op) (.eval t [] .done) := by
  have he : EnvGood op (fun _ => numerals) [] [] := by
    intro i b hb
    simp at hb
  exact fundamental h op _ _ he .done (doneGood op _)

#print axioms fundamental
#print axioms closedReader_accessible
#print axioms parameterFreeUniversalIndependent

end ParameterFreeReaders
