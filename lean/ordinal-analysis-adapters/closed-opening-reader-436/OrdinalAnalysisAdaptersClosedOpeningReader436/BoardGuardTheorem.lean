import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardGuardBinder
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

/-- Shape-preserving guard compatibility is local to the displayed
form. It asks nothing of unrelated ages or unused candidate slots. -/
def GuardShape : Form→Form→Nat→Nat→SlotBank→SlotBank→Link→Bool→Prop
 | .out,.out,r,s,_,_,l,dir => AgeMatch l dir r s
 | .slot i,.slot j,_,_,Q,R,l,dir => AgeMatch l dir i j ∧ Q i=R j
 | .arr a b,.arr c d,r,s,Q,R,l,dir =>
    GuardShape a c r s Q R l dir ∧ GuardShape b d r s Q R l dir
 | .closed a,.closed b,r,s,Q,R,l,dir | .fold a,.fold b,r,s,Q,R,l,dir =>
    ∀ T : Cell→Value→Prop,Stable T→
      GuardShape a b (r+1) (s+1) (extendSlots T Q) (extendSlots T R) (.lift none l) dir
 | _,_,_,_,_,_,_,_ => False

/-- Guard preservation in both link directions. The same exact raw
pad template is used in both directions: slot indices affect typing,
not erased runtime code. The induction is on original form syntax,
not on guard depth or semantic payloads. -/
theorem guardBoth (m d : Nat) (op : ParameterFreeReaders.Op) (A B : Form)
    (r s : Nat) (Q R : SlotBank) (l : Link) (dir : Bool)
    (hq : ∀ i,Stable (Q i)) (hr : ∀ i,Stable (R i))
    (h : GuardShape A B r s Q R l dir) :
    (∀ n x v e,Related m d op A r Q x v →
      Related m d op B s R (.guard n l dir x) (padValue A e v)) ∧
    (∀ n x v e,Related m d op B s R x v →
      Related m d op A r Q (.guard n l (!dir) x) (padValue A e v)) := by
  induction A generalizing B r s Q R l dir with
  | out =>
    cases B <;> try contradiction
    exact ⟨fun n x v e hv=>relatedGroundGuard h hv,
      fun n x v e hv=>relatedGroundGuard h.flip hv⟩
  | slot i =>
    cases B <;> try contradiction
    exact ⟨fun n x v e hv=>relatedSlotGuard h.1 h.2 hv,
      fun n x v e hv=>relatedSlotGuard h.1.flip h.2.symm hv⟩
  | arr a b ia ib =>
    cases B <;> try contradiction
    rename_i c f
    have ha := ia c r s Q R l dir hq hr h.1
    have hb := ib f r s Q R l dir hq hr h.2
    refine ⟨?_,?_⟩
    · intro n x v e hv
      exact guardArrowCore hr ha.2 hb.1 n x v e hv
    · intro n x v e hv
      exact guardArrowCore (dir:=!dir) hq
        (by intro n x v e hv; simpa using ha.1 n x v e hv)
        hb.2 n x v e hv
  | closed a ih =>
    cases B <;> try contradiction
    rename_i b
    have forward (T : Cell→Value→Prop) (hT : Stable T) :=
      (ih b (r+1) (s+1) (extendSlots T Q) (extendSlots T R) (.lift none l) dir
         (stableExtend hT hq) (stableExtend hT hr) (h T hT)).1
    have backward (T : Cell→Value→Prop) (hT : Stable T) :=
      (ih b (r+1) (s+1) (extendSlots T Q) (extendSlots T R) (.lift none l) dir
         (stableExtend hT hq) (stableExtend hT hr) (h T hT)).2
    exact ⟨fun n x v e hv=>guardedOpeningCore hq hr forward n x v e hv,
      fun n x v e hv=>guardedOpeningCore hr hq backward n x v e hv⟩
  | fold a ih =>
    cases B <;> try contradiction
    rename_i b
    have forward (T : Cell→Value→Prop) (hT : Stable T) :=
      (ih b (r+1) (s+1) (extendSlots T Q) (extendSlots T R) (.lift none l) dir
         (stableExtend hT hq) (stableExtend hT hr) (h T hT)).1
    have backward (T : Cell→Value→Prop) (hT : Stable T) :=
      (ih b (r+1) (s+1) (extendSlots T Q) (extendSlots T R) (.lift none l) dir
         (stableExtend hT hq) (stableExtend hT hr) (h T hT)).2
    exact ⟨fun n x v e hv=>guardedOpeningCore hq hr forward n x v e hv,
      fun n x v e hv=>guardedOpeningCore hr hq backward n x v e hv⟩

#print axioms guardBoth
end Aperture.Graded.Port.DirectReader
