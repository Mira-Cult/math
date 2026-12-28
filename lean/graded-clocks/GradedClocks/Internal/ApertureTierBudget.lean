import GradedClocks.Internal.ApertureTierBuild
import GradedClocks.Internal.ApertureTierWidth
import GradedClocks.Internal.ApertureTierTower
import GradedClocks.Internal.ApertureTierSmall

/-! Adequacy of the actual graded raw program at any sufficiently wide guard.
This is a term-to-budget theorem, independent of arithmetic extraction. -/
namespace Aperture.Graded

inductive Clean {P W : Type} (R : Rules P W) : State P W → Prop where
  | done (x) : Clean R (.run x [])
  | next {x k op} (all : ∀ a, Clean R (step R x k a op)) : Clean R (.run x (op::k))

namespace Realize
variable {g d : Nat} {b : Raw.Body g d} {s : Raw.Config g d} {t : Tree Nat}

theorem silentStep (x : Raw.Value g d) (op : Raw.Instr g d) (k a)
    (e : Raw.visible op = false) :
    step (Raw.rules b) x k a op = step (Raw.rules b) x k 0 op := by
  cases op with
  | loop n => cases n <;> rfl
  | _ => first | rfl | contradiction

theorem Shows.correct (e : Shows b s t) (acc : Acc (Edge (Raw.rules b)) s) :
    Clean (Raw.rules b) s ∧ branch Raw.visible s acc = t := by
  induction e with
  | done =>
    cases acc
    exact ⟨.done _,rfl⟩
  | @privateStep x k op t hidden _ ih =>
    rw [unfoldBranch]
    simp only [hidden,Bool.false_eq_true,ite_false]
    have q := ih (acc.inv (.move x k op 0))
    exact ⟨.next fun a => by rw [silentStep x op k a hidden]; exact q.1,q.2⟩
  | @ask x k f u _ ih =>
    rw [unfoldBranch]
    simp only [Raw.visible,ite_true]
    have q := fun a => ih a (acc.inv (.move x k (.ask f) a))
    exact ⟨.next fun a => (q a).1,congrArg Tree.node (funext fun a => (q a).2)⟩

end Realize
end Aperture.Graded

namespace Aperture.Tier
open Aperture.Graded
open Factor (program used label factor programWidth)
variable {m : Pure.T} {d : Nat}

/-- Computed on the typing derivation alone, with no simulation. -/
def guardFor (D : Deriv [] m .ground) := 3 * Scan.height D + 6

theorem admits (D : Deriv [] m .ground) (h : guardFor D ≤ d) : (program D).width ≤ d := by
  have := programWidth D
  unfold guardFor at h
  omega

theorem realizes (D : Deriv [] m .ground) (le : guardFor D ≤ d)
    {t : Tree Nat} (obs : Pure.Sees m t) :
    let ok := admits D le
    Clean (Graded.Raw.rules (Graded.Raw.annotate (program D) ok)) Graded.start ∧
      Graded.Raw.runTree (program D) ok false = t := by
  intro ok
  have h := Live.closed D le (Graded.Raw.annotate (program D) ok) rfl
  exact (Graded.Realize.launch h ((Factor.exactTree D _).mp obs)).correct
    (Graded.accessible (Graded.Raw.rawStops _ ok))

theorem wider (D : Deriv [] m .ground) (le : guardFor D ≤ d) :
    let ok := admits D le
    let result := Graded.Raw.runTree (program D) ok false
    Clean (Graded.Raw.rules (Graded.Raw.annotate (program D) ok)) Graded.start ∧
      Pure.Sees m result ∧
      (∀ s, (Pure.Sees m s ↔ s = result) ∧ (Pure.Sees (label (factor D)) s ↔ s = result)) ∧
      result = Graded.Raw.runTree (program D) (admits D (Nat.le_refl _)) false ∧
      Tree.Below result (Graded.cap (used D) (guardFor D) false) ∧
      Tree.Below result (Graded.capOmega false) ∧ ¬Tree.Below (Graded.capOmega false) result := by
  intro ok result
  obtain ⟨t,obs,_,uniq⟩ := Factor.observed D
  obtain ⟨clean,eq⟩ := realizes D le obs
  have same := (realizes D (Nat.le_refl _) obs).2
  have u := Factor.rawCap D (admits D (Nat.le_refl _)) false
  have v := Factor.rawOmega D (admits D (Nat.le_refl _)) false
  have r : result = t := eq
  rw [same] at u v
  rw [r]
  exact ⟨clean,obs,uniq,same.symm,u,v⟩

end Aperture.Tier

namespace Aperture.Tier

open Scan.Tower
open Factor (used program)
variable {m : Pure.T} {d : Nat}

def preGuard (g H : Nat) := 3 * budget g H + 6

theorem guardPre (D : Deriv [] m .ground) {g H} (grade : used D ≤ g)
    (types : authored D ≤ H) : guardFor D ≤ preGuard g H := by
  have := pre D grade types
  unfold guardFor preGuard
  omega

theorem controlGuard : guardFor Capture4.typing = 51 := rfl

theorem controlDelivery (le : 51 ≤ d) :
    let ok := admits Capture4.typing (Nat.le_trans (Nat.le_of_eq controlGuard) le)
    Graded.Clean (Graded.Raw.rules (Graded.Raw.annotate (program Capture4.typing) ok)) Graded.start ∧
      Graded.Raw.runTree (program Capture4.typing) ok false = Capture4.asked :=
  realizes _ (Nat.le_trans (Nat.le_of_eq controlGuard) le) Capture4.sees

end Aperture.Tier

namespace Aperture.Graded

/-- Widen the menu of colours without retargeting any existing hit.
This operation depends on the current command only. -/
def retained (g : Nat) : I → Nat → Nat
  | .wire 0 _ _, a+1 => a % (g+1) + 1
  | .wire (_+1) _ _, a+3 => a % (g+1) + 3
  | _, a => a

variable {g k d : Nat}

theorem retainedZero (g : Nat) (o : I) : retained g o 0 = 0 := by
  cases o <;> try rfl
  case wire h _ _ => cases h <;> rfl

theorem largerStep (le : g ≤ k) (d) (x l o a) :
    step (clock g d) x l a o = step (clock k d) x l (retained g o a) o := by
  have eq (u) : u % (g+1) % (k+1) = u % (g+1) :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos g)) (Nat.succ_le_succ le))
  cases o with
  | wire h z r =>
    cases h with
    | zero =>
      cases a with
      | zero => rfl
      | succ a => simp [retained,step,clock,eq]
    | succ h =>
      match a with
      | 0 | 1 | 2 => rfl
      | a+3 => simp [retained,step,clock,eq]
  | loop n => cases n <;> rfl
  | _ => rfl

theorem larger (le : g ≤ k) (keep : I → Bool) {s}
    (p : Stops (clock g d) s) (q : Acc (Edge (clock k d)) s) :
    Tree.Below (branch keep s (accessible p)) (branch keep s q) := by
  induction p with
  | blocked =>
    generalize accessible (Stops.blocked (R:=clock g d)) = h
    cases h; trivial
  | done x =>
    generalize accessible (Stops.done (R:=clock g d) x) = h
    cases h; trivial
  | @next x l o all ih =>
    let f := fun a => branch keep _ (accessible (all a))
    let h := fun a => branch keep _ (q.inv (.move x l o a))
    have e (a) : Tree.Below (f a) (h (retained g o a)) := by
      unfold h
      generalize q.inv (.move x l o (retained g o a)) = r
      revert r
      rw [← largerStep le]
      exact ih a
    rw [unfoldBranch,unfoldBranch keep x l o q]
    change Tree.Below (if keep o then .node f else f 0) (if keep o then .node h else h 0)
    split
    · exact fun a => ⟨_,e a⟩
    · simpa only [retainedZero] using e 0

theorem gradeMono (le : g ≤ k) (d : Nat) (full : Bool) :
    Tree.Below (cap g d full) (cap k d full) :=
  larger le _ (clockStops _ _) (accessible (clockStops _ _))

end Aperture.Graded

namespace Aperture.Tier

open Scan.Tower
open Factor (used program)
variable {m : Pure.T} {g H d : Nat}

/-- The same clock works for the whole family bounded beforehand
by grade and annotated height. The physical comparison is run at
the chosen guard; it does not claim step counts are guard-independent. -/
theorem bounded (D : Deriv [] m .ground) (grade : used D ≤ g) (le : guardFor D ≤ d) :
    let ok := admits D le
    let t := Graded.Raw.runTree (program D) ok false
    Graded.Clean (Graded.Raw.rules (Graded.Raw.annotate (program D) ok)) Graded.start ∧
      Pure.Sees m t ∧ (∀ u, Pure.Sees m u ↔ u = t) ∧
      Tree.Below t (Graded.cap g d false) ∧
      Tree.Below (Graded.Raw.runTree (program D) ok true) (Graded.cap g d true) := by
  intro ok t
  obtain ⟨clean,obs,unique,_⟩ := wider D le
  exact ⟨clean,obs,fun u => (unique u).1,
    Tree.trans (Factor.rawCap D ok false) (Graded.gradeMono grade d false),
    Tree.trans (Factor.rawCap D ok true) (Graded.gradeMono grade d true)⟩

theorem familyBudget (g H : Nat) (D : Deriv [] m .ground)
    (grade : used D ≤ g) (types : authored D ≤ H) :
    let d := preGuard g H
    let ok := admits D (guardPre D grade types)
    let t := Graded.Raw.runTree (program D) ok false
    Graded.Clean (Graded.Raw.rules (Graded.Raw.annotate (program D) ok)) Graded.start ∧
      Pure.Sees m t ∧ (∀ u, Pure.Sees m u ↔ u = t) ∧
      Tree.Below t (Graded.cap g d false) ∧
      Tree.Below (Graded.Raw.runTree (program D) ok true) (Graded.cap g d true) :=
  bounded D grade (guardPre D grade types)

theorem guardSmall (D : Deriv [] m .ground) (grade : used D ≤ 2)
    (types : Scan.Small.marked D ≤ H) : guardFor D ≤ 6*H + 6 := by
  have := Scan.Small.pre D grade types
  unfold guardFor
  omega

/-- Linear guard when the supplied annotations include normalized
specialization results, at grades through 2. -/
theorem smallBudget (H : Nat) (D : Deriv [] m .ground)
    (grade : used D ≤ 2) (types : Scan.Small.marked D ≤ H) :
    let d := 6*H + 6
    let ok := admits D (guardSmall D grade types)
    let t := Graded.Raw.runTree (program D) ok false
    Graded.Clean (Graded.Raw.rules (Graded.Raw.annotate (program D) ok)) Graded.start ∧
      Pure.Sees m t ∧ (∀ u, Pure.Sees m u ↔ u = t) ∧
      Tree.Below t (Graded.cap 2 d false) ∧
      Tree.Below (Graded.Raw.runTree (program D) ok true) (Graded.cap 2 d true) :=
  bounded D grade (guardSmall D grade types)

theorem anyWidth (D : Deriv [] m .ground) (grade : used D ≤ g) (types : authored D ≤ H)
    (le : guardFor D ≤ d) :
    let t := Graded.Raw.runTree (program D) (admits D le) false
    Pure.Sees m t ∧ Tree.Below t (Graded.cap g (preGuard g H) false) := by
  intro t
  obtain ⟨_,obs,unique,ub,_⟩ := familyBudget g H D grade types
  obtain ⟨_,p,_⟩ := wider D le
  refine ⟨p,?_⟩
  rw [(unique t).mp p]
  exact ub

end Aperture.Tier
