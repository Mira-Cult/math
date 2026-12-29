import OperationalCommon.WOEdits.StockSponsorLiveWOEdits
import SourceProofTransport.Sponsor.StockSponsorPhysical
import Lean.Meta.Tactic.Simp.RegisterCommand
import GradedClocks.Internal.AperturePrimitive
import GradedClocks.Internal.ApertureBatch
import GradedClocks.Internal.AperturePointers
import GradedClocks.Internal.AperturePR
import GradedClocks.Internal.ApertureBridge
import GradedClocks.Internal.ApertureWord
import GradedClocks.Internal.ApertureKBAdapter
import GradedClocks.Internal.ApertureKB
import GradedClocks.Internal.ApertureHistoryAdapter
import GradedClocks.Internal.ApertureHistory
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
import GradedClocks.Internal.ApertureDescent
import GradedClocks.Internal.ApertureOrder
import GradedClocks.Internal.ApertureGradedRecognizer
import Std
import GradedClocks.Internal.ApertureTier
import GradedClocks.Internal.ApertureRank
import GradedClocks.Internal.ApertureFork
import GradedClocks.Internal.ApertureTierObserved
import GradedClocks.Internal.ApertureTierFactor
import GradedClocks.Internal.ApertureTierGrade
import GradedClocks.Internal.ApertureTierEmit
import GradedClocks.Internal.ApertureTierRealize
import GradedClocks.Internal.ApertureTierLive
import GradedClocks.Internal.ApertureTierScan
import GradedClocks.Internal.ApertureTierInterp
import GradedClocks.Internal.ApertureTierPorts
import GradedClocks.Internal.ApertureTierCode
import GradedClocks.Internal.ApertureTierMove
import GradedClocks.Internal.ApertureTierKappa
import GradedClocks.Internal.ApertureTierBuild
import GradedClocks.Internal.ApertureTierWidth
import GradedClocks.Internal.ApertureTierCoat
import GradedClocks.Internal.ApertureTierTower
import GradedClocks.Internal.ApertureTierSmall
import GradedClocks.Internal.ApertureTierBudget
import GradedClocks.Internal.ApertureGradedReplay
import FiniteOrderAnalysis.Internal.ApertureTierZeroGrade


/-!
**Search terms** · executable focused controller, visible witness delivery,
raw and literal private steps, grade retention. Only the current raw
instruction decides to ask, continue privately or finish.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source
open Aperture.Graded
open Aperture.Graded.Realize (Shows)
open Aperture.KB (Word)
open StockSponsor.Graph (follow Legal)
open StockSponsor.Graph.Numeric (yes)
open Aperture.Graded.Wide (literal literalOrder)

namespace Machine

variable {k g d K : Nat} {i : Target.Input k} {b : Graded.Raw.Body g d}

structure Frame (g d : Nat) where
  raw : Graded.Raw.Config g d
  cursor : Cursor
  word : Word

def initial (g d : Nat) : Frame g d := ⟨Graded.start,.start,[]⟩

def mark (K : Nat) (x : Frame g d) := Graph.index K d x.word

def Waiting (x : Frame g d) : Prop := ∃ v f l, x.raw = .run v (.ask f::l)

def tick (b : Graded.Raw.Body g d) (x : Frame g d) (n : Nat) : Option (Frame g d) :=
  match x.raw with
  | .run v (op::l) =>
    if Graded.Raw.visible op then
      some ⟨Graded.step (Graded.Raw.rules b) v l n op,x.cursor.read n,x.word ++ [n]⟩
    else
      some ⟨Graded.step (Graded.Raw.rules b) v l 0 op,x.cursor,x.word ++ [Graded.Raw.privateDigit b op]⟩
  | _ => none

def frame (b : Graded.Raw.Body g d) (x : Frame g d) (o : Descent.Stream) :=
  tick b x (o x.cursor.index)

/-- A terminal frame displays the complete certificate, including the
index and both witnesses. Its arrival costs the last physical step. -/
def answer (x : Frame g d) : Option (Nat × Nat × Nat) :=
  match x.raw,x.cursor with
  | .run _ [],.edge n u v => some (n,u,v)
  | _,_ => none

def Hit (K : Nat) (x : Frame g d) := follow K d Graded.start x.word = some (Graded.Raw.project x.raw)

variable {x y : Frame g d} {n : Nat}

theorem Hit.step (le : g ≤ K) (h : Hit K x) (e : tick b x n = some y) :
    Hit K y ∧ ∃ a, y.word = x.word ++ [a] := by
  rcases x with ⟨s,c,w⟩
  cases s with
  | blocked => contradiction
  | run v l =>
    cases l with
    | nil => contradiction
    | cons op l =>
      change follow K d Graded.start w = some (Graded.Raw.project (.run v (op::l))) at h
      cases a : Graded.Raw.visible op with
      | false =>
        simp only [tick,a,Bool.false_eq_true,↓reduceIte,Option.some.injEq] at e
        subst y
        refine ⟨?_,_,rfl⟩
        unfold Hit
        simp only [Graph.follow_append h,Graded.Raw.stepMap,Graded.largerStep le]
        rfl
      | true =>
        simp only [tick,a,↓reduceIte,Option.some.injEq] at e
        subst y
        refine ⟨?_,_,rfl⟩
        have digit : Graded.retained g (Graded.Raw.instr op) ((Graded.Raw.control b op).getD n) = n := by
          cases op <;> first | rfl | contradiction
        unfold Hit
        simp only [Graph.follow_append h,Graded.Raw.stepMap,Graded.largerStep le,digit]
        rfl

theorem decrease (le : g ≤ K) (h : Hit K x) (e : tick b x n = some y) :
    Legal (mark K x) ∧ Legal (mark K y) ∧ test literal (mark K y) (mark K x) = 1 := by
  obtain ⟨z,a,p⟩ := Hit.step le h e
  refine ⟨Graph.live h,Graph.live z,yes.mpr ?_⟩
  unfold mark
  unfold Hit at z
  rw [p] at z ⊢
  exact Graph.snoc_lt h z

def grade (i : Target.Input k) := Tier.Factor.used (Target.typed i).proof
def width (i : Target.Input k) := (Target.budget i).2
def body (i : Target.Input k) : Graded.Raw.Body (grade i) (width i) :=
  Graded.Raw.annotate (Target.program i) (Target.fits i)

theorem gradeOK (i : Target.Input k) : grade i ≤ k-2 :=
  Nat.le_trans (Nat.le_of_eq (Target.gradeEq i)) (Tier.Native.Ask.Static.gradeLimit i)

theorem reveals {m : Pure.T} (D : Tier.Deriv [] m .ground) (w : Tier.guardFor D ≤ d) :
    let p := Tier.Factor.program D
    let ok := Tier.admits D w
    Shows (Graded.Raw.annotate p ok) Graded.start (Graded.Raw.runTree p ok false) := by
  intro p ok
  have h := Graded.Live.closed D w (Graded.Raw.annotate p ok) rfl
  exact Graded.Realize.launch h ((Tier.Factor.exactTree D _).mp (Tier.wider D w).2.1)

theorem exposes (i : Target.Input k) :
    Shows (body i) Graded.start (Target.tree i false) :=
  reveals (Target.typed i).proof (Nat.le_of_eq (Target.widthEq i))

end Machine

end StockSponsor.Live.WOEditor
