import OperationalCommon.WORoom.StockSponsorLiveWORoom
import FiniteOrderAnalysis.Internal.ApertureDiagramPlane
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


/-!
**Search terms** · principal WO proof consumer, Stock cut with a live input premise,
real binder, graph totality implication, literal sequent spine.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture

open Tier.Source
open Aperture.Bridge (PR test)

variable {k : Nat}

def context (k : Nat) := (Ctx.empty k).push .real

def graphBody : Fm := .ex .nat (Bridge.graph (.var 1) (.var 0))

def unique : Fm := .all .nat (.all .nat (.all .nat
  (.imp (.and (Bridge.graph (.var 2) (.var 1)) (Bridge.graph (.var 2) (.var 0)))
    (.eqN (.var 1) (.var 0)))))

def packet : Fm := .and (.all .nat graphBody) unique

def matrix (p : PR 2) : Fm :=
  .and (Bridge.graph (.var 2) (.var 1))
    (.and (Bridge.graph (.succ (.var 2)) (.var 0)) (.neg (Formula.formula p)))

def output (p : PR 2) : Fm := .ex .nat (.ex .nat (.ex .nat (matrix p)))

def opened (p : PR 2) : Fm := .imp packet (output p)

def sentence (p : PR 2) := Bridge.WO (Formula.formula p)

theorem shape (p : PR 2) : sentence p = .all .real (opened p) := rfl

theorem reopen (p : PR 2) : (opened p).subst .real 0 (.setVar .nat 0) = opened p := by
  have e : Names.assign 0 0 (Formula.formula p) = Formula.formula p :=
    Names.assignRep _ _ _ _ _
  exact congrArg (fun f => Fm.imp packet (.ex .nat (.ex .nat (.ex .nat
    (.and (Bridge.graph (.var 2) (.var 1))
      (.and (Bridge.graph (.succ (.var 2)) (.var 0)) (.neg f))))))) e

theorem realOK (g : 2 ≤ k) : (Ctx.empty k).allows .real = true := by
  simp only [Ctx.allows,Ctx.empty,List.length_replicate,decide_eq_true_eq]
  exact g

theorem scope (g : 2 ≤ k) (p : PR 2) :
    packet.wf (context k) = true ∧ (output p).wf (context k) = true := by
  have h := Names.twoOrMore p g
  change ((Ctx.empty k).allows .real && (packet.wf (context k) &&
    (output p).wf (context k))) = true at h
  rw [Bool.and_eq_true,Bool.and_eq_true] at h
  exact h.2

theorem packetOK (g : 2 ≤ k) : packet.wf (context k) = true := (scope g .zero).1

theorem bodyOK (g : 2 ≤ k) (p : PR 2) : (opened p).wf (context k) = true := by
  have w := scope g p
  simp only [opened,Fm.wf,w.1,w.2,Bool.and_self]

theorem variableOK (g : 2 ≤ k) : (Tm.setVar .nat 0).has (context k) .real = true := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [Nat.add_comm]
  rfl

def demand (p : PR 2) : Pf :=
  .allL .real (opened p) (.setVar .nat 0) (.impL
    (.unfocusR 1 (.wkR (output p) (.id packet)))
    (.unfocusL 1 (.wkL packet (.id (output p)))))

theorem demandOK (g : 2 ≤ k) (p : PR 2) :
    infer (context k) (demand p) = some ⟨[sentence p,packet],[output p]⟩ := by
  have w := scope g p
  have a : (context k).allows .real = true := (Ctx.allows_push _ _ _).trans (realOK g)
  have b : (opened p).wf ((context k).push .real) = true :=
    Room.formula (Room.push (Room.empty .real) .real) (bodyOK g p)
  simp only [demand,infer,a,b,variableOK g,w.1,w.2,↓reduceIte,insertAt?,
    Option.map_some,Bool.and_self,reopen,shape,decide_true]
  simp only [opened,↓reduceIte]

/-- The left premise contains the supplied proof byte-for-byte. The right
premise demands the value at the *actual* graph eigenvariable. -/
def knot (i : Target.Input k) : Pf :=
  .cut (sentence i.code)
    (.wkL packet (.unfocusR 1 (.wkR (output i.code) i.proof))) (demand i.code)

theorem knotOK (g : 2 ≤ k) (i : Target.Input k) :
    infer (context k) (knot i) = some ⟨[packet],[output i.code]⟩ := by
  have w := scope g i.code
  have a : (sentence i.code).wf (context k) = true :=
    Room.formula (Room.empty .real) (Names.twoOrMore i.code g)
  have b : infer (context k) i.proof = some ⟨[],[sentence i.code]⟩ :=
    Room.grow (Room.empty .real) i.checked
  simp only [knot,infer,w.1,w.2,a,b,demandOK g,↓reduceIte,insertAt?,
    Option.map_some,Bool.and_self,decide_true]

def shell (p : PR 2) (q : Pf) : Pf := .allR .real (opened p) ⟨[],[]⟩ (.impR q)

theorem shellOK (g : 2 ≤ k) (p : PR 2) {q : Pf}
    (h : infer (context k) q = some ⟨[packet],[output p]⟩) :
    infer (Ctx.empty k) (shell p q) = some ⟨[],[sentence p]⟩ := by
  change infer ((Ctx.empty k).push .real) q = _ at h
  have w : (opened p).wf ((Ctx.empty k).push .real) = true := bodyOK g p
  simp only [shell,infer,w,h,realOK g,Seq.wf,Seq.lift,List.map_nil,List.all_nil,
    Bool.and_self,↓reduceIte,shape]
  simp only [opened,↓reduceIte]

theorem source (g : 2 ≤ k) (i : Target.Input k) :
    infer (Ctx.empty k) (shell i.code (knot i)) = infer (Ctx.empty k) i.proof :=
  (shellOK g _ (knotOK g i)).trans i.checked.symm

end StockSponsor.Live.WOEditor
