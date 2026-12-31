import ParameterFreeReaders.StreamSemantics

namespace ParameterFreeReaders.Stream

/-- Linear form of an actual microstep trace, convenient for comparing
a partial run with its unique terminal extension. -/
inductive Path (op : Op) (g : Nat → Nat) : Config → Nat → Config → Nat → Prop where
  | refl (c : Config) (q : Nat) : Path op g c q c q
  | step {c d e q r} : next op c (digit g c q)=some d →
      Path op g d (consume c q) e r → Path op g c q e r

theorem Path.trans {op g c d e q r s}
    (h : Path op g c q d r) (h' : Path op g d r e s) : Path op g c q e s := by
  induction h with
  | refl => exact h'
  | step hstep hp ih => exact .step hstep (ih h')

theorem Trace.toPath {op g c d q r} (h : Trace op g c q d r) : Path op g c q d r := by
  induction h with
  | refl c q => exact .refl c q
  | step h => exact .step h (.refl _ _)
  | trans _ _ ih ih' => exact ih.trans ih'

theorem Path.toTrace {op g c d q r} (h : Path op g c q d r) : Trace op g c q d r := by
  induction h with
  | refl c q => exact .refl c q
  | step h hp ih => exact (Trace.step h).trans ih

theorem consumeLe (c : Config) (q : Nat) : q≤consume c q := by
  unfold consume
  split <;> omega

theorem consumeBound (c : Config) (q : Nat) : consume c q≤q+1 := by
  unfold consume
  split <;> omega

theorem Path.monotone {op g c d q r} (h : Path op g c q d r) : q≤r := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hstep hp ih => exact Nat.le_trans (consumeLe _ _) ih

theorem doneNext (op : Op) (v : Value) (n : Nat) :
    next op (.ret v .done) n=none := by simp [next,privateNext]

theorem donePath {op g v q d r} (h : Path op g (.ret v .done) q d r) :
    d=.ret v .done ∧ r=q := by
  cases h with
  | refl => exact ⟨rfl,rfl⟩
  | step hstep hp => rw [doneNext] at hstep; contradiction

/-- Every actual partial execution on the same oracle consumes no
more replies than a terminal execution. Determinism is used only at
the actual microstep, not assumed about an abstract strategy. -/
theorem Path.leTerminalGeneral {op g c d e q r s}
    (h : Path op g c q e r) (terminal : ∀ n, next op e n=none)
    (h' : Path op g c q d s) : s≤r := by
  induction h generalizing d s with
  | refl =>
    cases h' with
    | refl => exact Nat.le_refl _
    | step hstep hp =>
      rw [terminal] at hstep
      contradiction
  | @step c c' e q r hstep hp ih =>
    cases h' with
    | refl => exact Nat.le_trans (consumeLe _ _) hp.monotone
    | step hstep' hp' =>
      rw [hstep] at hstep'
      cases hstep'
      exact ih terminal hp'

theorem Path.leTerminal {op g c d q r s v}
    (h : Path op g c q (.ret v .done) r)
    (h' : Path op g c q d s) : s≤r :=
  h.leTerminalGeneral (doneNext op v) h'

/-- No draw count between the endpoints of an actual execution can
be skipped: administrative transitions consume zero and a draw one. -/
theorem Path.at {op g c d q r} (h : Path op g c q d r)
    {k : Nat} (hq : q≤k) (hk : k≤r) : ∃ e, Path op g c q e k := by
  induction h with
  | refl c q =>
    have e : k=q := by omega
    subst k
    exact ⟨c,.refl c q⟩
  | @step c d e q r hstep hp ih =>
    by_cases e : k=q
    · subst k; exact ⟨c,.refl c q⟩
    · have h' : consume c q≤k := Nat.le_trans (consumeBound c q) (by omega)
      obtain ⟨x,hx⟩ := ih h' hk
      exact ⟨x,.step hstep hx⟩

#print axioms Path.leTerminal
#print axioms Path.at

end ParameterFreeReaders.Stream
