import OperationalCommon.WOOccurrence.StockSponsorLiveWOOccurrence
import OperationalCommon.WONormal.StockSponsorLiveWONormal
import Std
import GradedClocks.Internal.ApertureTier
import GradedClocks.Internal.ApertureRank
import GradedClocks.Internal.ApertureFork
import GradedClocks.Internal.ApertureTierObserved
import GradedClocks.Internal.ApertureTierFactor
import GradedClocks.Internal.ApertureTierGrade
import GradedClocks.Internal.ApertureGradedRank
import GradedClocks.Internal.ApertureTierEmit
import GradedClocks.Internal.ApertureTierScan
import GradedClocks.Internal.ApertureTierCoat
import GradedClocks.Internal.ApertureTierAlias
import GradedClocks.Internal.ApertureTierDirect
import GradedClocks.Internal.ApertureTierRealize
import GradedClocks.Internal.ApertureTierLive
import GradedClocks.Internal.ApertureTierInterp
import GradedClocks.Internal.ApertureTierPorts
import GradedClocks.Internal.ApertureTierCode
import GradedClocks.Internal.ApertureTierMove
import GradedClocks.Internal.ApertureTierKappa
import GradedClocks.Internal.ApertureTierBuild
import GradedClocks.Internal.ApertureTierWidth
import GradedClocks.Internal.ApertureTierTower
import GradedClocks.Internal.ApertureTierSmall
import GradedClocks.Internal.ApertureTierBudget
import GradedClocks.Internal.ApertureTrace
import GradedClocks.Internal.AperturePrefix
import GradedClocks.Internal.ApertureTierDelivery
import GradedClocks.Internal.ApertureTwoColour
import GradedClocks.Internal.ApertureRaw
import GradedClocks.Internal.ApertureWidth
import GradedClocks.Internal.ApertureSyntax
import GradedClocks.Internal.ApertureSpecialize
import GradedClocks.Internal.ApertureCPS
import GradedClocks.Internal.ApertureSimulation
import GradedClocks.Internal.ApertureCpsScope
import GradedClocks.Internal.ApertureTyping
import GradedClocks.Internal.ApertureContinuation
import GradedClocks.Internal.ApertureTypedSeed
import GradedClocks.Internal.ApertureTierFThree
import GradedClocks.Internal.ApertureTierOriginal
import GradedClocks.Internal.ApertureTierCBV
import GradedClocks.Internal.ApertureTierRuns
import GradedClocks.Internal.ApertureReader
import GradedClocks.Internal.ApertureOnline
import GradedClocks.Internal.ApertureReadTerm
import GradedClocks.Internal.ApertureOnlineSeed
import GradedClocks.Internal.AperturePrimitive
import GradedClocks.Internal.ApertureChurch
import GradedClocks.Internal.ApertureOracle
import GradedClocks.Internal.ApertureDialogue
import GradedClocks.Internal.ApertureOracleIter
import GradedClocks.Internal.ApertureOracleSim
import GradedClocks.Internal.ApertureOracleType
import GradedClocks.Internal.ApertureOracleCompile
import GradedClocks.Internal.ApertureOracleModel
import GradedClocks.Internal.ApertureOracleTotal
import GradedClocks.Internal.ApertureOracleSource
import GradedClocks.Internal.ApertureOracleStream
import GradedClocks.Internal.ApertureTierOracle
import ArithmeticCalculus.Embedding
import GradedClocks.Internal.ApertureTierSource
import GradedClocks.Internal.ApertureTierIndexed
import GradedClocks.Internal.ApertureTierAliases
import GradedClocks.Internal.ApertureTierTame
import GradedClocks.Internal.ApertureTierMethods
import GradedClocks.Internal.ApertureTierFrame
import GradedClocks.Internal.ApertureTierNeeds
import GradedClocks.Internal.ApertureTierLK
import GradedClocks.Internal.ApertureTierPair
import GradedClocks.Internal.ApertureTierNumeric
import GradedClocks.Internal.ApertureTierEnter
import GradedClocks.Internal.ApertureTierStability
import GradedClocks.Internal.ApertureTierStabilize
import GradedClocks.Internal.ApertureTierAxioms
import GradedClocks.Internal.ApertureTierOpening
import GradedClocks.Internal.ApertureTierNumber
import GradedClocks.Internal.ApertureTierNumRules
import GradedClocks.Internal.ApertureTierPresent
import GradedClocks.Internal.ApertureTierComprehension
import GradedClocks.Internal.ApertureTierRoute
import GradedClocks.Internal.ApertureTierEvidence
import GradedClocks.Internal.ApertureTierColumns
import GradedClocks.Internal.ApertureTierExchange
import GradedClocks.Internal.ApertureTierFamilyGuard
import GradedClocks.Internal.ApertureTierSetRules
import GradedClocks.Internal.ApertureTierFold
import ArithmeticCalculus.Scope
import GradedClocks.Internal.ApertureTierArithmetic
import GradedClocks.Internal.ApertureBatch
import GradedClocks.Internal.AperturePointers
import GradedClocks.Internal.AperturePR
import GradedClocks.Internal.ApertureWitnessPR
import GradedClocks.Internal.ApertureBridge
import GradedClocks.Internal.ApertureWitnessCounter
import GradedClocks.Internal.ApertureWord
import GradedClocks.Internal.ApertureKBAdapter
import GradedClocks.Internal.ApertureKB
import GradedClocks.Internal.ApertureAddressed
import GradedClocks.Internal.ApertureHistoryAdapter
import GradedClocks.Internal.ApertureHistory
import GradedClocks.Internal.ApertureSupremum
import GradedClocks.Internal.ApertureFormula
import GradedClocks.Internal.AperturePositiveShape
import GradedClocks.Internal.AperturePositiveBundle
import GradedClocks.Internal.AperturePositiveRec
import GradedClocks.Internal.ApertureWitnessFactor
import GradedClocks.Internal.AperturePositiveGuard
import GradedClocks.Internal.ApertureReflectBundle
import GradedClocks.Internal.AperturePositiveStable
import GradedClocks.Internal.ApertureReflectRec
import GradedClocks.Internal.ApertureReflectGuard
import GradedClocks.Internal.AperturePositiveTrack
import GradedClocks.Internal.AperturePositiveCost
import GradedClocks.Internal.ApertureOnlineControl
import GradedClocks.Internal.ApertureOracleDescent
import GradedClocks.Internal.ApertureWitnessBounce
import GradedClocks.Internal.ApertureWitnessScan
import GradedClocks.Internal.ApertureWitnessAnalysis
import GradedClocks.Internal.ApertureOpenLK
import GradedClocks.Internal.ApertureOpenIntro
import GradedClocks.Internal.ApertureOpenPair
import GradedClocks.Internal.ApertureOpenNeeds
import GradedClocks.Internal.ApertureOpenFold
import GradedClocks.Internal.AperturePositiveSpine
import GradedClocks.Internal.ApertureOpenClose
import GradedClocks.Internal.ApertureOpenEigen
import GradedClocks.Internal.ApertureOpenModel
import GradedClocks.Internal.ApertureOpenMatching
import GradedClocks.Internal.ApertureTierMeter
import GradedClocks.Internal.ApertureTierFailure
import GradedClocks.Internal.ApertureTierReader
import GradedClocks.Internal.ApertureTierAgreement
import GradedClocks.Internal.ApertureTierProofOracle
import GradedClocks.Internal.ApertureTierKeep
import GradedClocks.Internal.ApertureTierTolls
import GradedClocks.Internal.ApertureTierCharge
import GradedClocks.Internal.ApertureTierSpan
import GradedClocks.Internal.ApertureTierLedger
import GradedClocks.Internal.ApertureTierSourceCost
import GradedClocks.Internal.ApertureTierSourceBudget
import GradedClocks.Internal.ApertureTierProofBudget


/-!
**Search terms** · active cut retirement, source-indexed renewal, exact terminal
occurrences, first failure as a complete proof editor on all streams.
No externally supplied well-founded relation or strategy.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source

variable {k : Nat} {i : Target.Input k} {p : PR 2} {c : Cursor}
  {t : Tree Nat} {r : Nat → Tree Nat}

structure Closing (i : Target.Input k) (n x y : Nat) : Prop where
  bad : test i.code y x ≠ 1
  before : infer (context k) (Cursor.pending i (.edge n x y)) =
    some (Cursor.goal i.code (.edge n x y))
  left : owned (context k) (Cursor.pending i (.edge n x y))
    (Cursor.active (.edge n x y)) i.proof
  after : ∃ q : Pf, infer (Ctx.empty k) q = some ⟨[],[negated i.code x y]⟩ ∧
    infer (context k) (close i.code n x y q) = some (Cursor.goal i.code (.edge n x y))

theorem closing (g : 2 ≤ k) (i : Target.Input k) (n x y : Nat) (h : test i.code y x ≠ 1) :
    Closing i n x y := by
  obtain ⟨q,hq⟩ := ground g i.code x y h
  exact ⟨h,Cursor.pendingOK g i _,(Cursor.sponsor g i _).2.1,q,hq,closeOK g _ _ _ _ hq⟩

inductive Edits (i : Target.Input k) : Cursor → Tree Nat → Prop where
  | retire {n x y} : Closing i n x y → Edits i (.edge n x y) .leaf
  | renew {c : Cursor} {r : Nat → Tree Nat} : Cursor.Issue i c → (∀ y, Edits i (c.read y) (r y)) →
      Edits i c (.node r)

theorem Edits.normal (g : 2 ≤ k) (a : Edits i c t) :
    Normal k (context k) (c.goal i.code) t := by
  induction a with
  | retire e => exact Normal.witness g _ _ _ _ e.bad
  | renew _ _ ih => exact Normal.request g _ _ ih

theorem Edits.split (a : Edits i c (.node r)) :
    Cursor.Issue i c ∧ ∀ y, Edits i (c.read y) (r y) := by
  cases a with
  | renew h k => exact ⟨h,k⟩

theorem Edits.done (a : Edits i c .leaf) : ∃ n x y, c = .edge n x y ∧ Closing i n x y := by
  cases a with
  | retire e => exact ⟨_,_,_,rfl,e⟩

def Aligned (p : PR 2) : Cursor → Tree Nat → Prop
  | .start, u => Failure.Exact (test p) u
  | .first x, u => Failure.At (test p) x u
  | .edge _ x y, u => if test p y x = 1 then Failure.At (test p) y u else u = .leaf

theorem notDone {x : Nat} (h : Failure.At (test p) x .leaf) : False := by
  obtain ⟨_,_,a⟩ := h (fun _ => 0)
  exact Nat.noConfusion a

theorem Aligned.branch (h : Aligned p c (.node r)) :
    c.More p ∧ ∀ y, Aligned p (c.read y) (r y) := by
  have step (x : Nat) (a : Failure.At (test p) x (.node r)) (n y : Nat) :
      Aligned p (.edge n x y) (r y) := by
    rw [Aligned]
    split
    · exact a.next ‹_›
    · exact a.stop ‹_›
  cases c with
  | start => exact ⟨trivial,(show Failure.Exact _ _ from h).next⟩
  | first x => exact ⟨trivial,step _ h 0⟩
  | edge n x y =>
    rw [Aligned] at h
    split at h
    · exact ⟨‹test p y x = 1›,step _ h (n+1)⟩
    · contradiction

theorem alignedEdits (g : 2 ≤ k) (a : Aligned i.code c t) : Edits i c t := by
  induction t generalizing c with
  | leaf =>
    cases c with
    | start =>
      obtain ⟨_,_,e⟩ := (show Failure.Exact _ _ from a) (fun _ => 0)
      exact False.elim (Nat.noConfusion e)
    | first x => exact (notDone (x := x) (p := i.code) a).elim
    | edge n x y =>
      rw [Aligned] at a
      split at a
      · exact (notDone a).elim
      · exact .retire (closing g i n x y ‹_›)
  | node r ih =>
    have e := a.branch
    exact .renew (Cursor.issue g i c e.1) (fun y => ih y (e.2 y))

theorem actual (g : 2 ≤ k) (i : Target.Input k) : Edits i .start (Target.tree i false) :=
  alignedEdits g (Target.first i)

theorem focused (g : 2 ≤ k) (i : Target.Input k) :
    infer (Ctx.empty k) (shell i.code (knot i)) = infer (Ctx.empty k) i.proof ∧
    Normal k (Ctx.empty k) ⟨[],[sentence i.code]⟩ (Target.tree i false) :=
  ⟨source g i,Normal.outer g _ ((actual g i).normal g)⟩

#print axioms actual
#print axioms focused

end StockSponsor.Live.WOEditor
