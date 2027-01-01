import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalSigmaSource
/-! The numerical course underlying the exact Sigma1 induction
realizer. A failed stage is witnessed by its first failed receipt;
its predecessor supplies a valid synthesized witness and therefore
exhibits a failed step. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary.Functional
open L2Logic.L2

theorem scanFirst (g : Nat→Nat) (n : Nat) (h : scanVal g n≠0) :
    ∀ j<(scanVal g n)-1,g j=0 := by
  induction n with
  | zero=>exact False.elim (h rfl)
  | succ n ih=>
    by_cases a:scanVal g n=0
    · by_cases b:g n=0
      · exact False.elim (h (by simp [scanVal,a,b]))
      · have all:= (scanZero g n).mp a
        simpa [scanVal,a,b] using all
    · simpa only [scanVal,a,ite_false] using ih a

@[reducible] def indStepShape (p : Form) := forallShape .nat (implShape (shape p) (shape p))
@[reducible] def indGoalShape (p : Form) := forallShape .nat (shape p)
@[reducible] def indFullShape (p : Form) := implShape (shape p) (implShape (indStepShape p) (indGoalShape p))

def stepAtV {p : Form} (s : Values (indStepShape p).witness) (i : Nat) :
    Values (shape (.imp p p)).witness :=
  Values.call [.nat] (implShape (shape p) (shape p)).witness s (.cons i .nil)

def courseStep {Γ p} (d : SigmaBridge (.nat::Γ) p) (s : Values (indStepShape p).witness)
    (f : Nat→Nat) (ρ : DEnv Γ) (i acc : Nat) : Nat :=
  let w:=d.synthValue f (extendD (A:=.nat) ρ i) acc
  let v:=impOutV (stepAtV s i) w
  d.answer f (extendD (A:=.nat) ρ (i+1)) v

def course {Γ p} (d : SigmaBridge (.nat::Γ) p)
    (s : Values (indStepShape p).witness) (b : Values (shape p).witness)
    (f : Nat→Nat) (ρ : DEnv Γ) (n : Nat) : Nat :=
  Nat.rec (d.answer f (extendD (A:=.nat) ρ (0:Nat)) b) (courseStep d s f ρ) n

def courseCheck {Γ p} (d : SigmaBridge (.nat::Γ) p)
    (s : Values (indStepShape p).witness) (b : Values (shape p).witness)
    (f : Nat→Nat) (ρ : DEnv Γ) (i : Nat) : Nat :=
  d.test.den f (extendD (A:=.nat) ρ i) (course d s b f ρ i)

def previousIndex (g : Nat→Nat) (n : Nat) : Nat :=
  (scanVal g (n+1)-1)-1

def stepRequestValue {Γ p} (d : SigmaBridge (.nat::Γ) p)
    (s : Values (indStepShape p).witness) (b : Values (shape p).witness)
    (f : Nat→Nat) (ρ : DEnv Γ) (n : Nat) : Values (indStepShape p).counter :=
  let i:=previousIndex (courseCheck d s b f ρ) n
  let w:=d.synthValue f (extendD (A:=.nat) ρ i) (course d s b f ρ i)
  let v:=impOutV (stepAtV s i) w
  .cons i (w.append (d.counter f (extendD (A:=.nat) ρ (i+1)) v))

def indMatrix {p : Form} (e : DEnvS) (x : Nat) : Matrix (indFullShape p) :=
  impMatrix (holds (e.withNum x 0) p)
    (impMatrix (forallMatrix .nat (fun i=>impMatrix (holds (e.withNum x i) p)
      (holds (e.withNum x (i+1)) p))) (forallMatrix .nat (fun i=>holds (e.withNum x i) p)))

theorem stepImpMatrix {a b : Shape} (P : Matrix a) (Q : Matrix b)
    (v : Values (implShape a b).witness) (w : Values a.witness) (y : Values b.counter) :
    impMatrix P Q v (w.append y) ↔
      (P w (Values.call (a.witness++b.counter) a.counter
        (Values.split (b.witness.map (arrows a.witness)) v).2 (w.append y))→
      Q (Values.call a.witness b.witness
        (Values.split (b.witness.map (arrows a.witness)) v).1 w) y) := by
  simp [impMatrix,Values.split_append]

/-- The induction matrix holds at every conclusion challenge whenever
its base and step premise matrices hold at the selected counters. -/
theorem courseCorrect {Γ p} (d : SigmaBridge (.nat::Γ) p) (e : Env Γ) (x : Nat)
    (h : d.Valid (body0 e x)) (f : Nat→Nat) (ρ : DEnv Γ)
    (b : Values (shape p).witness) (s : Values (indStepShape p).witness)
    (n : Nat) (c : Values (shape p).counter)
    (base : holds ((e.den f ρ).withNum x 0) p b (d.counter f (extendD (A:=.nat) ρ (0:Nat)) b))
    (step : forallMatrix .nat (fun i=>impMatrix (holds ((e.den f ρ).withNum x i) p)
      (holds ((e.den f ρ).withNum x (i+1)) p)) s (stepRequestValue d s b f ρ n)) :
    holds ((e.den f ρ).withNum x n) p (d.synthValue f (extendD (A:=.nat) ρ n) (course d s b f ρ n)) c := by
  let g:=courseCheck d s b f ρ
  have zero : g 0=0 := by
    have q:=base
    rw [←body0Exact e x 0 f ρ] at q
    exact h.extractCorrect f (extendD (A:=.nat) ρ 0) b q
  have final : g n=0 := by
    by_cases ok:scanVal g (n+1)=0
    · exact (scanZero g (n+1)).mp ok n (Nat.lt_succ_self _)
    · exfalso
      let j:=scanVal g (n+1)-1
      have fail:=scanNonzero g (n+1) ok
      have prev:=scanFirst g (n+1) ok
      have nonz : j≠0:=fun eq=>fail.2 (eq ▸ zero)
      let i:=j-1
      have ij : i+1=j:=by unfold i; omega
      have gi : g i=0:=prev i (by omega)
      have gi1 : g (i+1)≠0:=by rw [ij]; exact fail.2
      let w:=d.synthValue f (extendD (A:=.nat) ρ i) (course d s b f ρ i)
      let v:=impOutV (stepAtV s i) w
      let y:=d.counter f (extendD (A:=.nat) ρ (i+1)) v
      change impMatrix (holds ((e.den f ρ).withNum x i) p)
        (holds ((e.den f ρ).withNum x (i+1)) p) (stepAtV s i) (w.append y) at step
      have hs:= (stepImpMatrix _ _ _ _ _).mp step
      have good:=h.synthCorrect f (extendD (A:=.nat) ρ i) (course d s b f ρ i)
        (impChallengeV (stepAtV s i) w y) gi
      rw [body0Exact] at good
      have bad:=hs good
      change holds ((e.den f ρ).withNum x (i+1)) p v y at bad
      rw [←body0Exact e x (i+1) f ρ] at bad
      exact gi1 (h.extractCorrect f (extendD (A:=.nat) ρ (i+1)) v bad)
  have q:=h.synthCorrect f (extendD (A:=.nat) ρ n) (course d s b f ρ n) c final
  rwa [body0Exact] at q

#print axioms courseCorrect
end Ground.Elementary.Functional
