import Lean.Meta.Tactic.Simp.RegisterCommand
import GradedClocks.Internal.AperturePrimitive
import GradedClocks.Internal.ApertureBatch
import GradedClocks.Internal.AperturePointers
import GradedClocks.Internal.AperturePR
import GradedClocks.Internal.ApertureBridge
import GradedClocks.Internal.ApertureKBAdapter
import GradedClocks.Internal.ApertureHistoryAdapter
import GradedClocks.Internal.ApertureCompare
import GradedClocks.Internal.ApertureRecognizer
import GradedClocks.Internal.ApertureNumeric
import GradedClocks.Internal.ApertureLinkCode
import GradedClocks.Internal.ApertureGradedRank
import GradedClocks.Internal.ApertureGradedLinkCode
import GradedClocks.Internal.ApertureGradedBoxCode
import GradedClocks.Internal.ApertureGradedStateCode
import GradedClocks.Internal.ApertureGradedFaces
import GradedClocks.Internal.ApertureGradedWireCode
import GradedClocks.Internal.ApertureGradedTransition
import GradedClocks.Internal.ApertureOrder
import GradedClocks.Internal.ApertureGradedRecognizer
import GradedClocks.Internal.ApertureWideMap
import GradedClocks.Internal.ApertureWideStep
import GradedClocks.Internal.ApertureWideKernel
import GradedClocks.Internal.ApertureWideProgram
import FiniteOrderAnalysis.Internal.ApertureBasalLookupSound

/-! Both components of the moving pool equation at diagram numbers.
There is no assertion that a pool length, word or index is standard. -/
namespace Aperture.Names.Mixed.Numerics.Pane.Machine
open Z3Source Z3Source.Diagram Bridge Formula
open Aperture.Names.Mixed.Numerics.Machine
  (ifZero ifEq ifLt sum diff ap_zero ap_eq ap_lt ap_pair ap_add ap_sub ap_inc ap_const
   ap_one ap_two ap_hd ap_tl ap_left ap_right ap_cons ap_entry)
open Aperture.Names.Mixed.Numerics.BasalColours.Machine
noncomputable section
variable {vmax : Nat} {B : Base}
open scoped Classical


def protect (d f : Q B) :=
  makeGuard d (numeral B (Graded.Code.link (.shift 0))) (numeral B 0) f

theorem ap_protect (d f : Code.E) (s : Q B) :
    one (Graded.Wide.protect d f) s = protect (one d s) (one f s) := by
  simp only [Graded.Wide.protect,protect,ap_makeGuard,ap_const]

def slot (d f : Q B) :=
  makeGuard d (numeral B (Graded.Code.link (.shift 1))) (numeral B 0) f

theorem ap_slot (d f : Code.E) (s : Q B) :
    one (Graded.Wide.slot d f) s = slot (one d s) (one f s) := by
  simp only [Graded.Wide.slot,slot,ap_makeGuard,ap_const]

def drag (d w n : Q B) :=
  loop Graded.Wide.drag n (encode d (encode w 0))

theorem seenDrag {Y : Type} {a : Y → Assign.Map} {f g h : Y → Q B}
    (p : Rich a) (x : Term a f) (y : Term a g) (z : Term a h) :
    Term a (fun t => drag (f t) (g t) (h t)) :=
  Term.loop Graded.Wide.drag z (x.encode (y.encode (Term.fixed p 0)))

theorem drag_step (d w n : Q B) :
    drag d w (S n) =
    let q := drag d w n
    encode (first q) (encode (tail (first (second q)))
      (push (slot (first q) (head (first (second q)))) (second (second q)))) := by
  rw [drag,loop_s]
  simp only [Graded.Wide.drag,ap_pair,ap_tl,ap_left,ap_right,ap_slot,ap_hd,ap_cons,evProj1]
  rfl

theorem drag_state (d w n : Q B) :
    first (drag d w n) = d ∧ first (second (drag d w n)) = loop Code.tails n w := by
  refine inductionQ (P := fun i => first (drag d w i) = d ∧
    first (second (drag d w i)) = loop Code.tails i w) ?_ ?_ ?_ n
  · apply Form.conj
    · apply same
      · apply Term.first; apply seenDrag <;> word_expr
      · word_expr
    · apply same
      · apply Term.first; apply Term.second; apply seenDrag <;> word_expr
      · apply Term.loop <;> word_expr
  · simp [drag]
  · rintro i ⟨e,h⟩
    simp only [drag_step,first_pair,second_pair,e,h,loop_s,tail_step]
    exact ⟨True.intro,True.intro⟩

theorem drag_item {i j n : Q B} (d w : Q B) (e : S (j+i) = n) :
    item (second (second (drag d w n))) i = slot d (item w j) := by
  refine inductionQ (P := fun n => ∀ i j, S (j+i)=n →
    item (second (second (drag d w n))) i = slot d (item w j)) ?_ ?_ ?_ n i j e
  · apply allQ; apply allQ; apply Form.arr
    · word_expr
    · apply same
      · apply Term.item
        · apply Term.second; apply Term.second; apply seenDrag <;> word_expr
        · word_expr
      · have program (s : Q B) :
            one (Graded.Wide.slot (Code.left (.proj 0)) (Code.right (.proj 0))) (encode d s) =
            slot d s := by rw [ap_slot,ap_left,ap_right,evProj1,first_pair,second_pair]
        simp only [← program]
        apply Term.one; apply Term.encode
        · word_expr
        · apply Term.item <;> word_expr
  · intro i j e; exact (S_ne_zero _ e).elim
  · intro n h i j u
    rw [drag_step]
    simp only [second_pair,(drag_state _ _ _).1,(drag_state _ _ _).2]
    rcases split i with rfl|⟨i,rfl⟩
    · rw [add_zero,S_inj] at u
      rw [item_zero,head_push,u]; rfl
    · rw [S_inj,add_s] at u
      rw [item_push,h i j u]

def movePool (d l : Q B) :=
  encode (first l) (two (Code.revMap (.proj 0)) (first l)
    (second (second (drag d (second l) (first l)))))

theorem ap_movePool (d l : Code.E) (s : Q B) :
    one (Graded.Wide.movePool d l) s = movePool (one d s) (one l s) := by
  simp only [Graded.Wide.movePool,movePool,drag,loop,ap_pair,ap_left,ap_two,
    ap_right,ap_const,num_zero]

theorem moved_item {i : Q B} (d l : Q B) (h : i < first l) :
    item (second (movePool d l)) i = slot d (item (second l) i) := by
  obtain ⟨j,e⟩ := h
  rw [s_add] at e
  have r := e
  rw [add_comm] at r
  rw [movePool,second_pair,evRevMap,sweep_item _ _ r,evProj1,drag_item _ _ e]

end
end Aperture.Names.Mixed.Numerics.Pane.Machine
