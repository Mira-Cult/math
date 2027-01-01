import GradedClocks.ClosedOpening.Numerical.Transition
import GradedClocks.ClosedOpening.Numerical.Faithful
import GradedClocks.ClosedOpening.Numerical.Wire
import GradedClocks.ClosedOpening.Numerical.Words
import GradedClocks.ClosedOpening.Numerical.Comparison

/-!
# The actual decorated transition and two-constituent order

Search terms · boardNextPR | Kleene–Brouwer | legal words | invalid pad |
finite external width | blocked vs illegal | cache exactness | full state

The step theorem holds even for unreachable states with malformed
payloads. An execution consumes its last digit precisely when the
partial result is positive, including the result one for a blocked
state. The two components share an input, never an intermediate state.
-/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical
open Aperture.Bridge Aperture.KB Aperture.Batch Aperture.Code

def boardNextPR (n d : Nat) : PR 2 :=
  transitionPR d launchPlanPR (buildDecisionPR n d) wireDecisionPR

theorem boardNextPR_exact (n d : Nat) (s : Position) (a : Nat) :
    test (boardNextPR n d) (stateCode s) a = optionStateCode (next n d a s) :=
  transitionPR_all launchPlanPR_exact (buildDecisionPR_all n d) wireDecisionPR_all s a

theorem successor_iff (n d : Nat) (s : Position) (a : Nat) (t : Option Position) :
    test (boardNextPR n d) (stateCode s) a = optionStateCode t ↔ next n d a s = t := by
  rw [boardNextPR_exact]
  exact ⟨optionStateCode_inj, congrArg optionStateCode⟩

abbrev evalMove (n d : Nat) (s : Position) (a : Nat) :=
  test (boardNextPR n d) (stateCode s) a

theorem refused (n d : Nat) (v : Cell) (l : List Cell) (k : List Frame) (q : Plan)
    (a : Nat) (bad : q.build n d l.length a = none) :
    evalMove n d (.run v (.build q l :: k)) a = 1 := by
  rw [evalMove,boardNextPR_exact,refuse a v k bad]
  rfl

theorem illegal (n d : Nat) (v : Cell) (k : List Frame) (w : Raw.Stencil 0) (i : Nat) (r : Bool)
    (a : Nat) (bad : a ≠ Raw.wireCode w) :
    evalMove n d (.run v (.wire w i r :: k)) a = 0 := by
  rw [evalMove,boardNextPR_exact]
  simp only [next,legalDigit,bad,decide_false,Bool.false_eq_true,ite_false,optionStateCode]

theorem everyAsk (n d : Nat) (v f : Cell) (k : List Frame) (a : Nat) :
    evalMove n d (.run v (.ask f :: k)) a =
      stateCode (.run (wrap d (.num a true)) (.call (wrap d f) :: .observe :: k)) + 1 := by
  rw [evalMove,boardNextPR_exact,everyAnswer]
  rfl

def finalPR (n d : Nat) (s : Position) := Words.resultPR (boardNextPR n d) (stateCode s)
def decoratedPR (n d : Nat) := boardWordPR (boardNextPR n d)
def acceptedPR (n d : Nat) := acceptsPR n d (boardNextPR n d)
def orderPR (n d : Nat) := comparePR (acceptedPR n d)

theorem finalPR_exact (n d : Nat) (s : Position) (i : Nat) :
    unary (finalPR n d s) i = optionStateCode (play n d s (unpack i)) := by
  let sim := boardSimulationAt (P := fun _ => True) n d (boardNextPR n d)
    (fun _ _ => trivial) (fun v a _ => boardNextPR_exact n d v a)
  rw [finalPR, Words.resultPR_exact sim s trivial]
  cases play n d s (unpack i) <;> rfl

theorem decoratedPR_exact (n d i : Nat) :
    unary (decoratedPR n d) i = if Port.legal n d (unpack i) then 1 else 0 :=
  boardWordPR_exact n d _ (fun s a _ => boardNextPR_exact n d s a) i

theorem acceptedPR_exact (n d i : Nat) :
    unary (acceptedPR n d) i = if accepts n d (unpack i) then 1 else 0 :=
  acceptsPR_exact n d _ (fun s a _ => boardNextPR_exact n d s a) i

theorem orderPR_exact (n d y x : Nat) :
    test (orderPR n d) y x = if (K n d).lt y x then 1 else 0 :=
  comparePR_exact (acceptedPR_exact n d) y x

/-! ## Tests of erasure and terminal behavior -/
namespace Controls
theorem acceptance (n d i : Nat) :
    unary (acceptedPR n d) i = 1 ↔
    (∃ q, Arrow.play (Arrow.board d) start (unpack i) = some q) ∨
    (0 < n ∧ ∃ t, play n d start (unpack i) = some t ∧ Good n d t) := by
  have gb {t : Position} (h : play n d start (unpack i) = some t) := good_play (good_start n d) h
  rw [acceptedPR_exact,accepts,legal]
  cases a : Arrow.play (Arrow.board d) start (unpack i) <;>
    cases b : play n d start (unpack i) <;> simp
  rw [and_iff_left (gb b)]
  omega

theorem outcome (n d i : Nat) (s : Position) (t : Option Position) :
    unary (finalPR n d s) i = optionStateCode t ↔ play n d s (unpack i) = t := by
  rw [finalPR_exact]
  exact ⟨optionStateCode_inj,congrArg optionStateCode⟩

theorem refusedThenAbsent (n d p a b : Nat) (hp : d < p) :
    unary (finalPR n d start) (pack [p,a]) = 1 ∧
    unary (finalPR n d start) (pack [p,a,b]) = 0 := by
  rw [finalPR_exact,finalPR_exact,unpack_pack,unpack_pack]
  let q : Position := .run .dot [.build (Plan.initial p) [wrap d .dot],.observe]
  have h : next n d a q = some .blocked := refuse a _ _ (overwidthBuild hp _ _ _)
  change optionStateCode ((next n d a q).bind fun t => play n d t []) = 1 ∧
    optionStateCode ((next n d a q).bind fun t => play n d t [b]) = 0
  rw [h]
  exact ⟨rfl,rfl⟩

theorem orderAll (n d i j : Nat) :
    test (orderPR n d) i j = 1 ↔
    (accepts n d (unpack i) = false ∧ (accepts n d (unpack j) ∨ i < j)) ∨
    (accepts n d (unpack i) ∧ accepts n d (unpack j) ∧ before (unpack i) (unpack j)) := by
  rw [orderPR_exact]
  cases hi : accepts n d (unpack i) <;> cases hj : accepts n d (unpack j) <;>
    simp [K,kbBefore,hi,hj]

theorem descend (n d a : Nat) (w : Word) (h : unary (acceptedPR n d) (pack (w ++ [a])) = 1) :
    test (orderPR n d) (pack (w ++ [a])) (pack w) = 1 := by
  rw [acceptedPR_exact,unpack_pack] at h
  rw [orderPR_exact,ite_eq_left (K_extension (by simpa using h))]

end Controls
/-- At one and the same raw state, even predicting whether the next
legal digit blocks requires the retained decorations. -/
theorem forgetFailure :
    ∃ s t : Position,
      play 1 2 start [2,2,1,0] = some s ∧
      play 1 2 start [2,12,1,0] = some t ∧
      forget.state s = forget.state t ∧
      evalMove 1 2 s 0 ≠ 1 ∧ evalMove 1 2 t 0 = 1 := by
  let p := Plan.initial 2
  let vs : List Cell := [wrap 2 .dot]
  let clos (A : Form) : Cell := wrap 2 (.clos ((p.child (.arr A .out)).lambda A .out) vs)
  let q (A : Form) : Position :=
    .run (clos A) [.build (p.child A) vs, .call (wrap 2 (clos A)), .observe]
  refine ⟨q .out, q (.arr .out .out), rfl, rfl, rfl, ?_, ?_⟩
  · rw [evalMove, boardNextPR_exact]
    intro e
    have h : next 1 2 0 (q .out) = some .blocked :=
      optionStateCode_inj (t := some .blocked) e
    change (some (.run (wrap 2 .dot) [.call (wrap 2 (clos .out)), .observe]) : Option Position) = some .blocked at h
    cases h
  · rw [evalMove, boardNextPR_exact]
    rfl

theorem rawCannotPredictBlock :
    ¬ ∃ (f : State Nat Nat → Nat → Prop), ∀ w s, play 1 2 start w = some s →
      ∀ a, f (forget.state s) a ↔ evalMove 1 2 s a = 1 := by
  rintro ⟨f, correct⟩
  obtain ⟨s,t,ps,pt,e,hs,ht⟩ := forgetFailure
  apply hs
  rw [←correct _ _ ps,e,correct _ _ pt]
  exact ht

end Aperture.Graded.Port.Numerical
