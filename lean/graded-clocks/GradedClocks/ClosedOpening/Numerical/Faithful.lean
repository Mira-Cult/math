import GradedClocks.ClosedOpening.Numerical.Codes

/-!
# Recovering every field of a decorated state

Search terms · faithful relabel | nested closure environment | cached tags |
injective instruction and state codes | terminal state versus failed transition

The argument works for any injective choice of the two payload encoders.
Projection onto the tag and arguments suffices for box recovery. The cache
is redundant and makes even the encoded dot box nonzero.
-/
set_option autoImplicit false

namespace Aperture.Graded.Port.Numerical
open Aperture.Batch Aperture.KB
open Aperture.PRA.Object (encodeInj)

private theorem words {u v : Word} : pack u = pack v ↔ u = v :=
  ⟨fun h => by simpa only [unpack_pack] using congrArg unpack h, congrArg pack⟩

private theorem bits {u v : Bool} : Aperture.Code.bit u = Aperture.Code.bit v ↔ u = v := by
  cases u <;> cases v <;> decide

private theorem pins {u v : Option Nat} : Aperture.Code.opt u = Aperture.Code.opt v ↔ u = v := by
  cases u <;> cases v <;> simp [Aperture.Code.opt]

private theorem links {u v : Link} : Code.link u = Code.link v ↔ u = v := by
  refine ⟨?_, congrArg Code.link⟩
  intro h
  have h' := (encodeInj.mp ((encodeInj.mp h).2))
  clear h
  rw [words] at h'
  induction u generalizing v <;> cases v <;>
    simp [Code.base, Code.flags, pins] at h' <;> grind

section
variable {P W : Type} (e : Relabel P W Nat Nat)
  (hp : Function.Injective e.plan) (hw : Function.Injective e.stencil)

include hp hw

/-- Joint recovery of boxes and nested environments, including closures. -/
theorem relabeledBoxes_injective : Function.Injective (Code.box ∘ e.box) := by
  intro x
  induction x using Box.rec (motive_2 := fun xs =>
      ∀ ys, xs.map (Code.box ∘ e.box) = ys.map (Code.box ∘ e.box) → xs = ys)
  case nil =>
    rename_i ys h
    simpa using h.symm
  case cons =>
    rename_i ys h
    cases ys <;> simp only [List.map_cons, List.map_nil, List.cons.injEq] at h <;> grind
  all_goals
    intro y h
    have arg := congrArg (fun n => (decode n).1) h
    clear h
    cases y <;> simp [Function.comp_apply, Relabel.box, Relabel.each, Code.box, Code.frame,
      decoded, Code.summary, encodeInj, bits, links, words] at arg <;> grind

/-- Both plan-bearing frames retain their own plan and captured pool. -/
theorem relabeledFrames_injective : Function.Injective (Code.instr ∘ e.frame) := by
  have hb {u v} : Code.box (e.box u) = Code.box (e.box v) ↔ u = v :=
    (relabeledBoxes_injective e hp hw).eq_iff
  intro i j h
  cases i <;> cases j <;>
    simp [Function.comp_apply, Relabel.frame, Code.instr, Code.pool, encodeInj, hp.eq_iff,
      hw.eq_iff, bits, links, hb, words, List.map_inj_right (f := Code.box ∘ e.box) (fun _ _ h =>
        relabeledBoxes_injective e hp hw h)] at h <;> grind

omit hp hw in
private theorem nonzero (x : Box Nat Nat) (k : Nat) :
    encode (Code.box x) k ≠ 0 := by
  have hz {i j : Nat} : encode i j = 0 ↔ i = 0 ∧ j = 0 :=
    encodeInj (c := 0) (d := 0)
  cases x <;> simp [Code.box, Code.frame, Code.summary, hz]

/-- The raw ABI is faithful after *any* injective payload relabel.
This includes empty stacks, malformed plans and unreachable captures. -/
theorem relabeled_injective : Function.Injective (Code.state ∘ e.state) := by
  have hb {u v} : Code.box (e.box u) = Code.box (e.box v) ↔ u = v :=
    (relabeledBoxes_injective e hp hw).eq_iff
  have zero_ne_running (x k) := Ne.symm (nonzero x k)
  intro s t h
  cases s <;> cases t <;>
    simp [Function.comp_apply, Relabel.state, Code.state, nonzero, zero_ne_running, encodeInj,
      Code.stack, hb, words, List.map_inj_right (f := Code.instr ∘ e.frame) (fun _ _ h =>
        relabeledFrames_injective e hp hw h)] at h <;> grind

end

theorem boxCode_inj {x y : Cell} (h : Code.box (payload.box x) = Code.box (payload.box y)) :
    x = y := relabeledBoxes_injective payload (fun _ _ => planEncode_inj) (fun _ _ => stencilEncode_inj) h

theorem stateCode_inj {s t : Position} (h : stateCode s = stateCode t) : s = t :=
  relabeled_injective payload (fun _ _ => planEncode_inj) (fun _ _ => stencilEncode_inj) h

theorem optionStateCode_inj {s t : Option Position} (h : optionStateCode s = optionStateCode t) :
    s = t := by
  cases s <;> cases t <;> simp [optionStateCode] at h <;> try rfl
  exact congrArg some (stateCode_inj h)

end Aperture.Graded.Port.Numerical
