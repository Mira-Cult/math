import GradedClocks.Internal.ApertureWitnessFactor

/-! Two adjacent tests with answers 1 (accepted) or 2 (rejected),
never 0. The first continuation corrects to a second use of the
same guard, not to a stored answer or a preselected transcript. -/
namespace Aperture.Bridge.Counter.Bounce
open Pure.Oracle Descent
open Aperture.Pure (extend)
open Arith (N)

def two : PR 2 := Code.inc (Code.inc .zero)
def edge : PR 2 :=
  Code.eqIf (.proj 1) .zero (Code.eqIf (.proj 0) .zero two (Code.inc .zero)) two

theorem spec (y x : Nat) : test edge y x = if x = 0 ∧ y ≠ 0 then 1 else 2 := by
  rw [test,edge,Code.runEq,Code.runEq]
  change (if x = 0 then (if y = 0 then 2 else 1) else 2) = _
  by_cases a : x = 0 <;> by_cases b : y = 0 <;> simp [a,b]

variable (g : Stream)

theorem second (h : test edge (g 1) (g 0) = 1) : test edge (g 2) (g 1) ≠ 1 := by
  rw [spec] at h
  rw [spec]
  split at h <;> split <;> omega

-- The continuation passed to the first equation proof re-enters
-- guard at index one, with a refutation of that second equation.
def again : E := .bind (.succ 3)
  (.bind (.call 5 0) (.bind (.lam deny) (.call 1 0)))
def correct : E := .bind (.lam again) (.call 1 0)
def ask : E := .bind .zero
  (.bind (.call 1 0) (.bind (.lam correct) (.call 1 0)))

def callback := Syntax.Proper.arr Bad N

def againTyped : Check [N,J,callback,N,Guard,Op] again N :=
  .bind (.succ rfl) (.bind (a := callback) (.call (a := N) rfl rfl)
    (.bind (a := Bad) (.lam (.bind (a := Op) (.lam .zero) (.call (a := Op) rfl rfl)))
      (.call (a := Bad) rfl rfl)))

def typed : Check [Op] (.lam ask) Pre :=
  .lam (.bind .zero (.bind (a := callback) (.call (a := N) rfl rfl)
    (.bind (a := Bad) (.lam (.bind (a := Op) (.lam againTyped) (.call (a := Op) rfl rfl)))
      (.call (a := Bad) rfl rfl))))

def locals (f k : Data) := extend f (extend (.num 0) (extend k initial))

theorem canReturn (f k t : Data) (hk : Protect edge g k) :
    Arr g (Elem edge g 0) (R edge g) (.clos again (extend t (locals f k))) := by
  intro x hx
  obtain ⟨l,hl,ok⟩ := hk 1
  let ρ := extend l (extend (.num 1) (extend x (extend t (locals f k))))
  obtain ⟨z,hz,valid⟩ := ok _ (denies (second g hx.2) ρ)
  exact ⟨z,.beta (.bind (.succ (n := 0) rfl) (.bind (.call hl)
    (.bind .lam (.call hz)))),valid⟩

theorem firstDenied (f k : Data) (hk : Protect edge g k) :
    FalseAt edge g 0 (.clos correct (locals f k)) := by
  intro t ht
  obtain ⟨z,hz,ok⟩ := ht _ (canReturn g f k t hk)
  exact ⟨z,.beta (.bind .lam (.call hz)),ok⟩

def proof : Negative edge where
  term := .lam ask
  typed := typed
  sound g := by
    refine ⟨_,.lam,?_⟩
    intro k hk
    obtain ⟨f,hf,ok⟩ := hk 0
    obtain ⟨z,hz,valid⟩ := ok _ (firstDenied g f k hk)
    exact ⟨z,.beta (.bind .zero (.bind (.call hf) (.bind .lam (.call hz)))),valid⟩

abbrev source := discharge edge proof
def chosen := if test edge (g 1) (g 0) = 1 then 1 else 0

theorem firstProbe (h : test edge (g 1) (g 0) = 1) (k u) :
    Run g (.run (probe edge) (localEnv k 0 u)) (.num 1) := by
  have r := probeRun g edge k 0 u
  rw [ite_eq_left h] at r
  exact r

theorem exact : Run g (.run source.term initial) (.num (chosen g)) := by
  apply Run.bind Run.lam
  apply Run.bind Run.lam
  apply Run.call
  apply Run.beta
  apply Run.bind Run.zero
  apply Run.bind (Run.call (Run.beta Run.lam))
  apply Run.bind Run.lam
  apply Run.call
  apply Run.beta
  unfold chosen
  split
  · rename_i h
    apply Run.bind (x := .num 1)
    · exact firstProbe g h _ _
    apply Run.bind Run.lam
    refine .recN (n := 1) rfl (.step .base (.advance (.beta .lam) (.beta ?_)))
    apply Run.bind Run.lam
    apply Run.call
    apply Run.beta
    apply Run.bind Run.lam
    apply Run.call
    apply Run.beta
    apply Run.bind Run.zero
    apply Run.call
    apply Run.beta
    refine .bind (.succ (n := 0) rfl) ?_
    apply Run.bind (Run.call (Run.beta Run.lam))
    apply Run.bind Run.lam
    apply Run.call
    apply Run.beta
    exact rejected _ _ 1 _ _ (second g h)
  · exact rejected _ _ 0 _ _ (by assumption)

theorem least :
    (∀ i, i < chosen g → test edge (g (i+1)) (g i) = 1) ∧
    test edge (g (chosen g+1)) (g (chosen g)) = 2 := by
  constructor
  · intro i hi
    unfold chosen at hi
    split at hi
    · have : i = 0 := by omega
      subst i; assumption
    · omega
  · have h := adequate edge g proof _ (exact g)
    rw [spec] at *
    split at h <;> simp_all

end Aperture.Bridge.Counter.Bounce
