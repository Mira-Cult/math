import GradedClocks.Internal.ApertureWitnessCounter

/-! Exact interface boundary for the remaining arithmetic transformation.
The reverse map wraps a witness using a real invocation of its continuation.
Thus this factorization neither presupposes truth of the input formula
nor reduces the remaining task to the mere existence of failing edges. -/
namespace Aperture.Bridge.Counter
open Pure.Oracle Descent
open Aperture.Pure (extend)
open Arith (N)

abbrev Correct (p : PR 2) (w : Source) :=
  ∀ g m, Run g (.run w.term initial) (.num m) → test p (g (m+1)) (g m) ≠ 1

-- h : J(N) → N at a failed edge. The body of λ_.0 is arbitrary
-- because no value realizes the underlying equation.
def deny : E := .bind (.lam .zero) (.call 1 0)
def send : E := .bind (.call 0 1) (.bind (.lam deny) (.call 1 0))

def sendTyped : Check [Guard,N,Op] send N :=
  .bind (a := Syntax.Proper.arr Bad N) (.call (a := N) rfl rfl)
    (.bind (a := Bad) (.lam (.bind (a := Op) (.lam .zero) (.call (a := Op) rfl rfl)))
      (.call (a := Bad) rfl rfl))

variable {p : PR 2} {w : Source}

theorem denies {g : Stream} {n : Nat} (e : test p (g (n+1)) (g n) ≠ 1) (ρ) :
    FalseAt p g n (.clos deny ρ) := by
  intro t ht
  obtain ⟨y,r,ok⟩ := ht (.clos .zero (extend t ρ)) (fun _ hv => False.elim (e hv.2))
  exact ⟨y,.beta (.bind .lam (.call r)),ok⟩

def wrap (ok : Correct p w) : Negative p where
  term := .bind w.term (.lam send)
  typed := .bind w.typed (.lam sendTyped)
  sound g := by
    let n := Addressed.task w.tree g
    have r : Run g (.run w.term initial) (.num n) := w.runOn g
    refine ⟨_,.bind r .lam,?_⟩
    intro k guard
    obtain ⟨f,hf,valid⟩ := guard n
    let ρ := extend f (extend k (extend (.num n) initial))
    obtain ⟨z,hz,hz'⟩ := valid _ (denies (ok g n r) ρ)
    exact ⟨z,.beta (.bind (.call hf) (.bind .lam (.call hz))),hz'⟩

-- Same numerical answer on every fixed stream; the wrapper also probes
-- the reported edge, so do not infer equality of the private read logs.
theorem roundTrip (ok : Correct p w) (g : Stream) (n : Nat) :
    Run g (.run (discharge p (wrap ok)).term initial) (.num n) ↔
    Run g (.run w.term initial) (.num n) := by
  have go : ∀ i, Run g (.run w.term initial) (.num i) →
      Run g (.run (discharge p (wrap ok)).term initial) (.num i) := by
    intro i hi
    exact .bind (.bind hi .lam) (.bind .lam (.call
      (.beta (.bind (.call (.beta .lam))
        (.bind .lam (.call (.beta (rejected p g i _ _ (ok g i hi)))))))))
  constructor
  · intro h
    have e := Data.num.inj ((go _ (w.runOn g)).unique h)
    exact e ▸ w.runOn g
  · exact go n

abbrev Lowering (rep : Representation) := (i : Input rep) → Negative i.code
variable {rep : Representation}

-- The remaining proof-dependent phase is a single explicit argument.
-- Its internal implementation of guards and stability is not claimed
-- here. The identity fields only group and forget intermediate data.
def assemble (back : Backend) (lower : Lowering rep) : Stages rep where
  toBackend := back
  Relativized := Input rep
  Stable := Sigma Negative
  Witness := Source
  extensionality i := i
  stabilize i := ⟨i.code,lower i⟩
  extract t := discharge t.1 t.2
  extracted w := w
  adequate i g m := adequate i.code g (lower i) m

def recover (s : Stages rep) : Lowering rep := fun i =>
  wrap (w := s.extracted (s.extract (s.stabilize (s.extensionality i)))) (s.adequate i)

theorem precise :
    Nonempty (Stages rep) ↔ Backend ∧ Nonempty (Lowering rep) := by
  constructor
  · rintro ⟨s⟩; exact ⟨s.toBackend,⟨recover s⟩⟩
  · rintro ⟨back,⟨lower⟩⟩; exact ⟨assemble back lower⟩

theorem impossible : ¬ Nonempty (Negative (Code.inc .zero)) := by
  rintro ⟨n⟩
  obtain ⟨_,_,h⟩ := computes _ (fun _ => 0) n
  exact h rfl

end Aperture.Bridge.Counter
