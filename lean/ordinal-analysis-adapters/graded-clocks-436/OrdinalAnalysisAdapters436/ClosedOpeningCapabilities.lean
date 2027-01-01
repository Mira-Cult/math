import GradedClocks.ClosedOpening
import GradedClocks.Internal.ApertureGradedSafe
import OrdinalAnalysis.Families
import OrdinalAnalysis.Capability.Reduction

/-! Structural-restriction witnesses for the actual grade-zero physical
clock and online closed-opening board. Histories are the *same words*,
not derived ranks or proof rosters. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters436.ClosedOpening
open Aperture.Graded OrdinalAnalysis
abbrev Index := Nat × Nat
abbrev Word := List Nat

/-- Interface depth and clock width are frozen before the first reply. -/
def rawLegal (i : Index) (w : Word) : Prop :=
  (Aperture.Arrow.play (clock 0 i.2) start w).isSome = true

def boardLegal (i : Index) (w : Word) : Prop := Port.accepts i.1 i.2 w = true

def rawFamily : RuleFamily Index Word where
  root := fun _=>[]
  legal := rawLegal
  step := fun i t s=>rawLegal i t ∧ ∃ a : Nat,t=s++[a]

def closedFamily : RuleFamily Index Word where
  root := fun _=>[]
  legal := boardLegal
  step := fun i t s=>boardLegal i t ∧ ∃ a : Nat,t=s++[a]

theorem actualRestriction : Capability.Reduction.StructuralRestriction rawFamily closedFamily where
  rootSame _ := rfl
  legalSubset _ _ h := Port.original h
  stepSubset _ _ _ _ _ h := ⟨Port.original h.1,h.2⟩

/-- Direct source-word projection, not comparison of rank names. -/
theorem depthMonotone (m n d : Nat) (h : m≤n) (w : Word) :
    boardLegal (m,d) w → boardLegal (n,d) w := Port.included h

theorem boardPrefix (m d : Nat) (w u : Word) :
    boardLegal (m,d) (w++u) → boardLegal (m,d) w := Port.parts

private theorem playAppend (R : Rules Nat Nat) (s : State Nat Nat) (w u : Word) :
    Aperture.Arrow.play R s (w++u) = (Aperture.Arrow.play R s w).bind (fun t=>Aperture.Arrow.play R t u) := by
  induction w generalizing s with
  | nil=>rfl
  | cons a w ih=>
    cases s with
    | blocked=>rfl
    | run x k=>cases k with
      | nil=>rfl
      | cons o k=>exact ih _

private theorem stopsAfter (R : Rules Nat Nat) (s t : State Nat Nat) (w : Word)
    (h : Stops R s) (e : Aperture.Arrow.play R s w=some t) : Stops R t := by
  induction w generalizing s with
  | nil=>cases e;exact h
  | cons a w ih=>
    cases h with
    | blocked=>contradiction
    | done x=>contradiction
    | next all=>exact ih _ (all a) e

private theorem rawAccessible (i : Index) (s : State Nat Nat) (hs : Stops (clock 0 i.2) s) :
    ∀ w : Word, Aperture.Arrow.play (clock 0 i.2) start w=some s → Acc (rawFamily.step i) w := by
  induction hs with
  | blocked=>
    intro w e
    constructor
    intro t ht
    obtain ⟨a, rfl⟩ := ht.2
    have hx := ht.1
    change (Aperture.Arrow.play (clock 0 i.2) start (w++[a])).isSome = true at hx
    rw [playAppend,e] at hx
    contradiction
  | done x=>
    intro w e
    constructor
    intro t ht
    obtain ⟨a,rfl⟩ := ht.2
    have hx := ht.1
    change (Aperture.Arrow.play (clock 0 i.2) start (w++[a])).isSome = true at hx
    rw [playAppend,e] at hx
    contradiction
  | next all ih=>
    intro w e
    constructor
    intro t ht
    obtain ⟨a,rfl⟩:=ht.2
    apply ih a
    rw [playAppend,e]
    rfl

private theorem rawWF (i : Index) : WellFounded (rawFamily.step i) := by
  constructor
  intro w
  cases e:Aperture.Arrow.play (clock 0 i.2) start w with
  | none=>
    constructor
    intro t ht
    obtain ⟨a,rfl⟩:=ht.2
    have hx:=ht.1
    change (Aperture.Arrow.play (clock 0 i.2) start (w++[a])).isSome = true at hx
    rw [playAppend,e] at hx
    contradiction
  | some s=>exact rawAccessible i s (stopsAfter _ _ _ _ (clockStops 0 i.2) e) w e

theorem actualAllLegal : Capability.Reduction.AllLegalFamily closedFamily where
  rootLegal i := by simp [closedFamily,boardLegal,Port.accepts,Aperture.Arrow.play]
  closed _ _ _ _ h:=h.1
  wf i := by
    apply Subrelation.wf (r:=InvImage (rawFamily.step i) Subtype.val)
    · intro a b h
      exact actualRestriction.stepSubset i b.val a.val b.property a.property h
    · exact InvImage.wf Subtype.val (rawWF i)

theorem restrictionSameRoot : Capability.Reduction.RestrictionSameRoot rawFamily closedFamily := actualRestriction.rootSame

theorem restrictionLegalSubset : Capability.Reduction.RestrictionLegalSubset rawFamily closedFamily := actualRestriction.legalSubset

theorem restrictionStepSubset : Capability.Reduction.RestrictionStepSubset rawFamily closedFamily := actualRestriction.stepSubset

theorem familyRootLegal : Capability.Reduction.FamilyRootLegal closedFamily := actualAllLegal.rootLegal

theorem familyMoveClosed : Capability.Reduction.FamilyMoveClosed closedFamily := actualAllLegal.closed

theorem familyAllStatesWF : Capability.Reduction.FamilyAllStatesWF closedFamily := actualAllLegal.wf

#print axioms actualRestriction
#print axioms actualAllLegal
#print axioms depthMonotone
end OrdinalAnalysisAdapters436.ClosedOpening
