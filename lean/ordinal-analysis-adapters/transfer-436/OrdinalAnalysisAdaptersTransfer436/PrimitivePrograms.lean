import ArithmeticCodingMathlib.SerializedMachineCompiler
import OrdinalAnalysisAdaptersTransfer436.CNFTransfer
import OrdinalAnalysisAdaptersTransfer436.BuchholzTransfer
import OrdinalAnalysisAdaptersTransfer436.VeblenTransfer
import OrdinalAnalysisAdaptersTransfer436.LaverTransfer
import OrdinalAnalysisAdaptersTransfer436.ClockTransfer
import OrdinalAnalysisAdaptersTransfer436.CollapseProgram

/-!
# Primitive calls to the notation programs
Search terms · unary PR interface | ambient arity | malformed argument list |
all-input characteristic function | packed comparison

This is the unary interface of ProgramDecode. The pair comparator takes
one packed number. A primitive call runs an actual decoded PR term. The
external characteristic function below is a specification only.
The semantic roster is noncomputable because it carries published orders
with noncomputable definitions. The check and call operations themselves
are the executable checkPR 1 and evalPR 1 on serialized primitive terms.
-/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.PrimitivePrograms

open OrdinalAnalysis
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open Aperture.Graded.PrimitiveDescent.Index
open Aperture.Bridge (PR)

/-- Unaccepted unary codes have no input slot at this interface. -/
def slots (i : Nat) := if checkPR 1 i then 1 else 0

def call (i : Nat) : List Nat → Nat
  | [x] => abi.denote i x
  | _ => 0

theorem rejectLength (i : Nat) (xs : List Nat) (bad : xs.length ≠ 1) : call i xs = 0 := by
  match xs with
  | [] => rfl
  | [_] => exact (bad rfl).elim
  | _::_::_ => rfl

/-- No recovery of syntax arity across interfaces from untagged indices. -/
theorem noAmbientArity (arity : Nat → Nat) :
    ¬ ∀ k (p : PR k), arity (serial p) = k := by
  intro h
  exact ((by decide) : (1:Nat) ≠ 2) ((h 1 .zero).symm.trans (h 2 .zero))

structure Test where
  index : Nat
  meaning : Nat → Prop
  accepted : abi.check index = true
  bit : ∀ x, abi.denote index x = 0 ∨ abi.denote index x = 1
  exact : ∀ x, abi.denote index x = 1 ↔ meaning x

structure Programs where
  legal : Test
  compare : Test

def fromRaw {A : Type} {O : Order A} {E : CodeEncoding A}
    (r : Capability.Realization.RawArithmeticDecision O E abi pairDecode) : Programs where
  legal := ⟨r.legalIndex, rawLegal O E, r.legalCheck, r.legalBit, r.legalExact⟩
  compare := ⟨r.compareIndex, fun x =>
    ∃ a b, pairDecode.decode x = some (a,b) ∧ rawBefore O E a b,
    r.compareCheck, r.compareBit, r.compareExact⟩

open Aperture.MarkerAddress Aperture.MarkerAddress.Graph
open OrdinalAnalysisAdapters436.VerifiedClocks

/-- On the chart compare even the padded codes, as in beforeCodePR.
This differs from the guarded strict relation on legal pairs. -/
def marker : Programs where
  legal := {
    index := serialFast (validCodePR interface 0)
    meaning n := validCode interface 0 n = true
    accepted := check_fastSerial _
    bit n := by rw [denote_fastSerial, validCodeExact]; split <;> simp
    exact := LaverTransfer.legality.exact.2 }
  compare := {
    index := serialFast (unaryPair (beforeCodePR interface 0))
    meaning n := beforeCode interface 0 (Aperture.Batch.decodeFast n).1
      (Aperture.Batch.decodeFast n).2 = true
    accepted := check_fastSerial _
    bit n := by rw [unaryPair_denote, beforeCodeExact]; split <;> simp
    exact n := by rw [unaryPair_denote, beforeCodeExact]; simp }

inductive Benchmark
  | epsilon | omegaOmega | gamma | fresh (m : Nat) | union | history | chart | collapse

noncomputable def programs : Benchmark → Programs
  | .epsilon => fromRaw (OrdinalAnalysisAdaptersPA436.CNF.decision none)
  | .omegaOmega => fromRaw (OrdinalAnalysisAdaptersPA436.CNF.decision
      (some (BeeperPA.Ordinal.Coding.tower 2)))
  | .gamma => fromRaw OrdinalAnalysisAdaptersVeblen436.gammaRawDecision
  | .fresh m => fromRaw (OrdinalAnalysisAdaptersParameterFree436.Tower.decision m)
  | .union => fromRaw OrdinalAnalysisAdaptersParameterFree436.countableEffective.decision
  | .history => fromRaw historyRawDecision
  | .chart => marker
  | .collapse => fromRaw OrdinalAnalysisAdaptersCollapseArithmetic436.ClockNativeDecision.rawArithmeticDecision

theorem Test.unary (t : Test) : slots t.index = 1 :=
  ite_eq_left t.accepted

theorem arities (b : Benchmark) :
    Capability.Realization.AritySpec slots
      [(programs b).legal.index, (programs b).compare.index] 1 := by
  constructor
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl <;> exact Test.unary _

noncomputable def selected (b : Benchmark) (comparison : Bool) :=
  if comparison then (programs b).compare else (programs b).legal

noncomputable def predicate (b : Benchmark) (comparison : Bool) :
    Capability.Realization.PrimitivePredicate abi.check slots call
      (fun x => [x]) (selected b comparison).meaning 1 :=
  let t := selected b comparison
  ⟨t.index, 1, ⟨t.accepted, t.unary⟩, fun _ => rfl, t.exact⟩

open Classical in
noncomputable def indicator (P : Nat → Prop) (n : Nat) := if P n then 1 else 0

noncomputable def characteristic (b : Benchmark) (comparison : Bool) :
    Capability.Realization.PrimitiveFunction abi.check slots call
      (fun x => [x]) (indicator (selected b comparison).meaning) := by
  let t := selected b comparison
  refine ⟨t.index, 1, ⟨t.accepted, t.unary⟩, fun _ => rfl, fun n => ?_⟩
  change abi.denote t.index n = indicator t.meaning n
  unfold indicator
  split
  · exact (t.exact n).mpr ‹_›
  · exact (t.bit n).resolve_right (mt (t.exact n).mp ‹_›)

/-- The decoder consumed by every paired comparison above. -/
theorem compareInput (a b : Nat) :
    pairDecode.decode (abi.pairInput a b) = some (a,b) :=
  OrdinalAnalysisAdapters436.ClockTransfer.pairs.roundTrip _ _

/-! ## Translation to Mathlib's partial recursive machine

Search terms · serialized PR | partrec code | compiler correctness |
input packing | halting and exact result

SerializedMachineCompiler folds each PR constructor to a machine on
vectors. The unary entry point first sends n to Nat.pair n 0.
Every natural number decodes to a Mathlib code. The evaluation
law establishes halting on the entire translated domain.
-/
open Aperture.ComputabilityBridge Nat.Partrec.Code

def machine : ComputationPresentation where
  name := "Mathlib Nat.Partrec.Code"
  accepts _ := true
  evaluates c x y := eval (Denumerable.ofNat Machine c) x = Part.some y

theorem deterministic : Capability.Realization.ComputationDeterministic machine :=
  fun _ _ _ _ h k => Part.some_injective (h.symm.trans k)

def compileIndex (i : Nat) : Nat :=
  Encodable.encode (Nat.Partrec.Code.comp (serializedCompile i)
    (.pair Nat.Partrec.Code.id .zero))

theorem compilePrimrec : Primrec compileIndex :=
  Primrec.encode.comp (primrec₂_comp.comp serializedCompilePR (Primrec.const _))

def translation : Capability.Realization.NumericalMachineTranslation abi machine where
  compile := compileIndex
  checked _ _ := rfl
  exact i x h := by
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp (show (decodePR 1 i).isSome = true from h)
    rw [← decode_canonical hp, denote_serial]
    change eval (Denumerable.ofNat Machine (compileIndex (serial p))) x = _
    rw [compileIndex, Denumerable.ofNat_encode]
    exact evalComp (evalPair (eval_id x) (show eval .zero x = Part.some 0 from rfl))
      (serializedCompileEval p (Aperture.Bridge.cons x Fin.elim0))

theorem Test.compiled (t : Test) (x : Nat) :
    machine.evaluates (compileIndex t.index) x 1 ↔ t.meaning x := by
  have e := translation.exact t.index x t.accepted
  exact ⟨fun h => (t.exact x).mp (Part.some_injective (e.symm.trans h)),
    fun h => (t.exact x).mpr h ▸ e⟩

end OrdinalAnalysisAdapters.PrimitivePrograms
