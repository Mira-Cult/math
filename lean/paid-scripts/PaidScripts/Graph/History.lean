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
import GradedClocks.Internal.ApertureWideDual
import GradedClocks.Internal.ApertureWideDualKernel
import GradedClocks.Internal.ApertureWideOmega
import GradedClocks.Internal.ApertureWideLiteral
import GradedClocks.Internal.ApertureTierDelivery

/-!
**Search terms** · graph clock | physical history | literal rootless order |
fundamental sequence | cofinal replies | quantitative Kleene–Brouwer bound

Keep every physical digit, including private controls. A current history is
indexed by the same grade and width throughout. No new order on histories.
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Graph

open Aperture hiding State Box Op clock step start wrap clockLabel Trace
open Aperture.KB (Word pack unpack before valid earlier)
open Aperture.Graded (State Box Op clock step start wrap clockLabel Trace capOmega)
open Aperture.Graded.Wide (literalOrder)

variable {g d : Nat} {h : Word}


abbrev GState := State Nat Nat
abbrev GBox := Box Nat Nat
abbrev GOp := Op Nat Nat

/-- Partial physical replay, stopping exactly at the end of the word. -/
def follow (g d : Nat) : GState → Word → Option GState
  | s, [] => some s
  | .run x (op :: k), a :: w => follow g d (step (clock g d) x k a op) w
  | _, _ :: _ => none

theorem follow_append {s t : GState} (run : follow g d s h = some t) (v : Word) :
    follow g d s (h ++ v) = follow g d t v := by
  induction h generalizing s with
  | nil => simp [follow] at run; subst t; rfl
  | cons a h ih =>
    cases s with
    | blocked => contradiction
    | run x k =>
      cases k with
      | nil => contradiction
      | cons op k => exact ih run

theorem follow_legal (g d : Nat) (s : GState) (w : Word) :
    (follow g d s w).isSome = Graded.Code.legal g d s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    cases s with
    | blocked => rfl
    | run x k =>
      cases k with
      | nil => rfl
      | cons op k => exact ih _

theorem traced {s t : GState} (run : follow g d s h = some t) :
    ∃ es, Trace (clock g d) clockLabel s es t ∧ es.length = h.length := by
  induction h generalizing s with
  | nil => simp [follow] at run; subst t; exact ⟨[],.nil _,rfl⟩
  | cons a h ih =>
    cases s with
    | blocked => contradiction
    | run x k =>
      cases k with
      | nil => contradiction
      | cons op k =>
        obtain ⟨es,e,l⟩ := ih (s := step (clock g d) x k a op) run
        exact ⟨_,.cons e,congrArg Nat.succ l⟩

theorem replayed {s t : GState} {es} (run : Trace (clock g d) clockLabel s es t) :
    ∃ w, follow g d s w = some t ∧ w.length = es.length := by
  induction run with
  | nil => exact ⟨[],rfl,rfl⟩
  | @cons x k op a es t rest ih =>
    obtain ⟨w,e,l⟩ := ih
    exact ⟨a :: w,e,congrArg Nat.succ l⟩

/-- The outer pair is in the history itself. Only the empty root is omitted. -/
def index (g d : Nat) (h : Word) := pack (g :: d :: h) - 1

theorem index_succ (g d : Nat) (h : Word) : index g d h + 1 = pack (g :: d :: h) := by
  simp [index,pack]

theorem index_word (g d : Nat) (h : Word) : unpack (index g d h + 1) = g :: d :: h := by
  rw [index_succ,KB.unpack_pack]

def Legal (i : Nat) := valid (capOmega true) (unpack (i+1)) = true

theorem index_legal (g d : Nat) (h : Word) :
    Legal (index g d h) ↔ (follow g d start h).isSome := by
  rw [Legal,index_word,follow_legal,Graded.Code.legalExact _ _ _ (Graded.accessible (Graded.clockStops g d))]
  rfl

theorem live {t} (e : follow g d start h = some t) : Legal (index g d h) :=
  (index_legal g d h).mpr (by rw [e]; rfl)

theorem lt_iff {i j : Nat} (u : Legal i) (v : Legal j) :
    literalOrder.lt i j ↔ before (unpack (i+1)) (unpack (j+1)) := by
  change earlier (capOmega true) (i+1) (j+1) = true ↔ _
  unfold Legal at u v
  simp [earlier,u,v]

theorem snoc_lt {t t' : GState} {n : Nat}
    (u : follow g d start h = some t) (v : follow g d start (h ++ [n]) = some t') :
    literalOrder.lt (index g d (h ++ [n])) (index g d h) := by
  rw [lt_iff (live v) (live u),index_word,index_word]
  exact KB.earlierExtension (g :: d :: h) n

theorem siblings (u : Word) (n m : Nat) (v w : Word) (hne : n ≠ m) :
    before (u ++ n :: v) (u ++ m :: w) = true ↔ n < m := by
  induction u with
  | nil => simp [before,hne]
  | cons i u ih => simpa [before] using ih

theorem snoc_cmp (u : Word) (n m : Nat) :
    before (u ++ [n]) (u ++ [m]) = true ↔ n < m := by
  by_cases e : n = m
  · subst m; simp [KB.irr]
  · exact siblings _ _ _ _ _ e

/-- If a predecessor first diverges *before* the end of h, all children
work. If it extends h, its next digit is bounded by its own word code. -/
theorem above (u v : Word) (b : before u v) (n : Nat) (bound : pack u ≤ n)
    (tail : Word) : before u (v ++ n :: tail) := by
  induction v generalizing u with
  | nil =>
    cases u with
    | nil => contradiction
    | cons i u =>
      have major (a : Nat) : a ≤ Batch.tri a := by
        cases a <;> simp [Batch.tri]
      have := major (i + pack u)
      rw [pack,Batch.encode] at bound
      simp only [List.nil_append,before,Bool.or_eq_true,decide_eq_true_eq]
      exact Or.inl (by omega)
  | cons j v ih =>
    cases u with
    | nil => contradiction
    | cons i u =>
      simp [before] at b ⊢
      rcases b with e|⟨e,f⟩
      · exact .inl e
      · rw [pack,Batch.encode] at bound
        exact .inr ⟨e,ih _ f (by omega)⟩

/-- Uniform modulus y+1, even for descendants of the chosen child. Also
covers every invalid numeric code in the literal order's initial segment. -/
theorem jump {y n : Nat} (lo : literalOrder.lt y (index g d h)) (hi : y < n)
    (tail : Word) (ok : Legal (index g d (h ++ n :: tail))) :
    literalOrder.lt y (index g d (h ++ n :: tail)) := by
  change earlier (capOmega true) (y+1) (index g d h + 1) = true at lo
  change earlier (capOmega true) (y+1) (index g d (h ++ n :: tail) + 1) = true
  unfold Legal at ok
  cases e : valid (capOmega true) (unpack (y+1)) with
  | false => simp [earlier,e,ok]
  | true =>
    simp [earlier,e,index_word] at lo
    simp only [earlier,e,ite_true,ok,Bool.true_and]
    rw [index_word]
    exact above _ _ lo.2 _ (by rw [KB.pack_unpack]; exact hi) tail

#print axioms index_legal
#print axioms jump

end StockSponsor.Graph
