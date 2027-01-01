import GradedClocks.ClosedOpening.Numerical.Interface

/-!
# Preservation of the full decorated payload domain

Search terms · launch fuel | cached tag | captured closure | child stencil |
saved Second | guard transport | partial board transition

A root plan may have arbitrary launch fuel. Every non-root plan introduced
by a successful Build satisfies the local validity test. The invariant
tracks stored plans and wire budgets recursively, including boxes that
become visible only after atom lookup or reopening a closure.
-/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical
open Aperture.Graded.Raw

mutual
def CellOK (n d : Nat) : Cell → Prop
  | .dot | .endMark | .num .. => True
  | .tag _ _ x | .gate x | .guard _ _ _ x | .iter _ x => CellOK n d x
  | .clos p l => planOK n d p ∧ PoolOK n d l
  | .arr u v _ _ f => wireOK d u ∧ wireOK d v ∧ CellOK n d f
  | .pair w _ _ f => wireOK d w ∧ CellOK n d f

def PoolOK (n d : Nat) : List Cell → Prop
  | [] => True
  | x :: l => CellOK n d x ∧ PoolOK n d l
end

def FrameOK (n d : Nat) : Frame → Prop
  | .build q l | .second q l => planOK n d q ∧ PoolOK n d l
  | .call x | .loop _ x | .ask x => CellOK n d x
  | .wire w _ _ => wireOK d w
  | _ => True

def StackOK (n d : Nat) : List Frame → Prop
  | [] => True
  | o :: k => FrameOK n d o ∧ StackOK n d k

def Good (n d : Nat) : Position → Prop
  | .blocked => True
  | .run x k => CellOK n d x ∧ StackOK n d k

theorem good_start (n d : Nat) : Good n d start := ⟨trivial, trivial, trivial⟩

variable {n d : Nat} {x : Cell} {k : List Frame}
theorem good_build {q : Plan} {l : List Cell}
    (h : Good n d (.run x (.build q l :: k))) : planOK n d q := h.2.1.1

theorem good_wire {w : Stencil 0} {z : Nat} {r : Bool}
    (h : Good n d (.run x (.wire w z r :: k))) : wireOK d w := h.2.1

theorem good_atom (x : Cell) {c i : Nat} {u : Cell} (hx : CellOK n d x)
    (e : atom x = some (c,i,u)) : CellOK n d u := by
  cases x with
  | dot => cases e; trivial
  | tag => cases e; exact hx
  | guard h m r f =>
    rw [atom] at e
    cases a : atom f with
    | none => rw [a] at e; cases e
    | some xyz =>
      obtain ⟨b,j,v⟩ := xyz
      have hv : CellOK n d v := by exact good_atom f hx a
      rw [a] at e
      cases w : m.get r b j with
      | none => simp [w] at e
      | some l =>
        simp only [Option.bind_eq_bind,Option.bind,w] at e
        split at e
        · cases e
        · cases e; exact hv
  | _ => cases e
termination_by x

private theorem good_pick {l : List Cell} (hl : PoolOK n d l)
    (hk : StackOK n d k) (i : Nat) : Good n d (pick l i k) := by
  induction l generalizing i with
  | nil => simp [pick,Good]
  | cons y l ih =>
    cases i with
    | zero => exact ⟨hl.1,hk⟩
    | succ i => exact ih hl.2 i

private theorem map_guard {l : List Cell} (hl : PoolOK n d l) :
    PoolOK n d (l.map (.guard d (.shift 1) false)) := by
  induction l with
  | nil => trivial
  | cons y l ih => exact ⟨hl.1, ih hl.2⟩

private theorem good_hit (hx : CellOK n d x) (hk : StackOK n d k)
    (z : Nat) (r : Bool) (c : Nat) : Good n d (hit d z r c x k) := by
  unfold hit
  split
  · trivial
  dsimp only
  split
  · exact ⟨hx,hk⟩
  cases e : atom (wrap d x) with
  | none => trivial
  | some xyz =>
    obtain ⟨b,i,u⟩ := xyz
    have hu := good_atom (wrap d x) hx e
    dsimp only
    split
    · split
      · exact ⟨hu,hk⟩
      · trivial
    · trivial

/-- Successful actions carry fully checked plans and bounded stencils. -/
def MoveOK (n d : Nat) : Move → Prop
  | .pick _ => True
  | .bind q | .replay q => q.valid n d = true
  | .feed q t => q.valid n d = true ∧ t.valid n d = true
  | .seal q w => q.valid n d = true ∧ wireOK d w

theorem build_move {q : Plan} {l a : Nat} {m : Move}
    (e : q.build n d l a = some m) : MoveOK n d m := by
  rw [Plan.build] at e
  split at e
  · generalize (clock 0 d).select q.fuel l a = r at e
    cases r with
    | pick j =>
      rw [Plan.choice] at e
      split at e <;> cases e
      trivial
    | bind _ =>
      simp only [Plan.choice,Option.bind_eq_bind] at e
      cases h : q.childBind with
      | none => simp [h] at e
      | some t =>
        simp only [h,Option.bind] at e
        split at e
        · cases e; assumption
        · cases e
    | feed =>
      simp only [Plan.choice] at e
      split at e
      · rename_i h; cases e; exact Bool.and_eq_true_iff.mp h
      · cases e
    | «seal» =>
      simp only [Plan.choice,Option.bind_eq_bind] at e
      generalize Form.get d (d+1) (a / 5) = w at e
      obtain ⟨f,y⟩ := w
      cases h : f.body with
      | none => simp [h] at e
      | some b =>
        simp only [h, Option.bind] at e
        split at e
        · rename_i w
          split at e
          · cases e; exact ⟨(Bool.and_eq_true_iff.mp w).1,Nat.le_refl _⟩
          · cases e
        · cases e
    | replay =>
      simp only [Plan.choice,Option.bind_eq_bind] at e
      generalize Form.get d (d+1) (a / 5) = w at e
      obtain ⟨f,y⟩ := w
      cases h : f.body with
      | none => simp [h] at e
      | some b =>
        simp only [h, Option.bind] at e
        split at e
        · rename_i w; cases e; exact (Bool.and_eq_true_iff.mp w).1
        · cases e
  · cases e

/-- The payload invariant even holds for the total step before filtering
noncanonical Wire digits. It imposes no liveness condition. -/
theorem good_step {o : Frame} (h : Good n d (.run x (o :: k))) (a : Nat) :
    Good n d (step (board n d) x k a o) := by
  obtain ⟨hx,ho,hk⟩ := h
  cases o with
  | launch => exact ⟨hx,⟨.inr ⟨a,rfl⟩,trivial,trivial⟩,trivial,hk⟩
  | build q l =>
    rw [step]
    change planOK n d q ∧ PoolOK n d l at ho
    simp only [board]
    cases e : q.build n d l.length a with
    | none => exact good_pick ho.2 hk l.length
    | some m =>
      have hm := build_move e
      cases m with
      | pick i => exact good_pick ho.2 hk i
      | bind t => exact ⟨⟨.inl hm,ho.2⟩,hk⟩
      | feed u v => exact ⟨hx,⟨.inl hm.1,ho.2⟩,⟨.inl hm.2,ho.2⟩,hk⟩
      | «seal» t w => exact ⟨hx,⟨.inl hm.1,ho.2⟩,trivial,hm.2,hk⟩
      | replay t => exact ⟨hx,⟨.inl hm,ho.2⟩,trivial,trivial,hk⟩
  | second => exact ⟨hx,ho,hx,hk⟩
  | transport => exact ⟨hx,hk⟩
  | call f =>
    cases f with
    | guard i m r g =>
      cases i with
      | zero => trivial
      | succ i => exact ⟨hx,ho,trivial,hk⟩
    | clos q l => exact ⟨hx,⟨ho.1,hx,ho.2⟩,hk⟩
    | arr => exact ⟨hx,ho.1,ho.2.2,ho.2.1,hk⟩
    | dot | num => exact ⟨hx,hk⟩
    | iter => exact ⟨hx,ho,hk⟩
    | _ => trivial
  | «unseal» => exact ⟨hx,trivial,hk⟩
  | opening =>
    cases x with
    | guard i m r g =>
      cases i with
      | zero => trivial
      | succ i => exact ⟨hx,trivial,trivial,hk⟩
    | clos => exact ⟨hx,⟨hx.1,map_guard hx.2⟩,hk⟩
    | pair => exact ⟨hx.2,trivial,hx.1,hk⟩
    | num i b =>
      cases b with
      | false => trivial
      | true => exact ⟨trivial,hk⟩
    | _ => trivial
  | wire w z r =>
    obtain ⟨i,u,hw⟩ := w
    have hi : i ≤ d := ho
    have child : i-1 ≤ d := Nat.le_trans (Nat.sub_le _ _) hi
    cases u with
    | blank => exact ⟨hx,hk⟩
    | hit c => exact good_hit hx hk z r c.val
    | arr => exact ⟨⟨child,child,hx⟩,hk⟩
    | pair => exact ⟨⟨child,hx⟩,hk⟩
  | loop m g =>
    cases m with
    | zero => exact ⟨hx,hk⟩
    | succ => exact ⟨hx,ho,ho,hk⟩
  | observe =>
    rw [step]
    split
    · exact ⟨hx,trivial⟩
    · rename_i f eq
      have hf := good_atom (wrap d x) (n := n) (d := d) hx eq
      exact ⟨hx,hf,hk⟩
    · trivial
  | ask => exact ⟨trivial,ho,trivial,hk⟩

theorem good_next {a : Nat} {s t : Position} (h : Good n d s)
    (e : next n d a s = some t) : Good n d t := by
  cases s with
  | blocked => cases e
  | run x l =>
    cases l with
    | nil => cases e
    | cons o k =>
      rw [next] at e
      split at e
      · cases e; exact good_step h a
      · cases e

theorem good_play {s t : Position} {w : List Nat} (h : Good n d s)
    (e : play n d s w = some t) : Good n d t := by
  induction w generalizing s with
  | nil => cases e; exact h
  | cons a w ih =>
    rw [play] at e
    cases f : next n d a s with
    | none => rw [f] at e; cases e
    | some u => rw [f] at e; exact ih (good_next h f) e

end Aperture.Graded.Port.Numerical
