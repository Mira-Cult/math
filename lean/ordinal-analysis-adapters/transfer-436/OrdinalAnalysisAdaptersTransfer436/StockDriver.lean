import PrimitiveDescent.Internal.PRDescentReviewNativeCore
import ArithmeticCoding.WordIndex
import OrdinalAnalysisAdaptersTransfer436.LaverTransfer
import OrdinalAnalysisAdaptersTransfer436.CollapseProgram

/-! Search terms · false singleton | Stock contradiction | paired checker |
deterministic accumulator | reversed physical digits | PR machine

Use the paired 0 = 1 reduction. The executable numerical accumulator is
total, including after a body stops. Its physical interpretation and
descent hold only on ready prefixes, independently of consistency or any
hypothetical contradiction. The single internal action uses Encoded.next
with the fixed policy. There is no external reply or proof edit here.

The paired checker and seed agree with ClockNativeChecker.pairedGraphDescent
and pairedCollapse. GraphMarkerOriginalDirect.launchPR precomposes this
seed program with its own inputPR. All statements here concern the common
paired stage, before specializing the input convention.
-/
set_option autoImplicit false
namespace StockDriver
open OrdinalAnalysis OrdinalAnalysis.Operational Capability.Reduction
open Z3Source Aperture.Bridge Aperture.Batch Aperture.Graded
open Aperture.Graded.PrimitiveDescent
open Aperture.Graded.PrimitiveDescent.Index (serialFast)
open Aperture.Code (unary loop iterate runIterate one two left right inc pair runOne
  runTwo runPair runInc runRevMap wordLengthPR wordLengthExact revMap)
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open OrdinalAnalysisAdapters.GradedClocks

open DescentReview.Native (falseSeq)

abbrev sig : Signature where
  Source := Nat
  Judgment := Nat
  Program := Nat
  State := Nat
  View := Nat × Nat × Nat
  Arm := Unit
  Port := Empty
  Reply := Nat

abbrev launch (x : Nat) := unary DescentReview.Raw.run01 x
def begins := unary Encoded.init
def advance := unary Encoded.next

def parts (x : Nat) := ((decode (decode x).2).1,(decode x).1,(decode (decode x).2).2)
def rebuild (v : Nat × Nat × Nat) := encode v.2.1 (encode v.1 v.2.2)

theorem recover (x : Nat) : rebuild (parts x) = x := by
  simp only [rebuild,parts,encoded]

def run (seed n : Nat) := loop advance n (begins seed)

def prefixAt (ahead x : Nat) : Prop :=
  ∃ (g d : Nat) (b : Raw.Body g d) (n : Nat),
    Ready b start (n + ahead) ∧ x = run (Encoded.seed b) n

def driverFor (P : PR 1) : Machine sig where
  compile := unary P
  init x := begins (unary P x)
  view := parts
  update x _ := some (advance x)
  valid := prefixAt 0
  invariant _ := prefixAt 1

abbrev driver := driverFor DescentReview.Raw.run01

theorem compiles (P : PR 1) (x : Nat) :
    (driverFor P).compile x = unary P x := rfl

def admits (x : Nat) :=
  ∃ (g : Nat) (p : Pf) (j : Seq), Walk.input g p = x ∧
    infer (Ctx.empty (g+2)) p = some j

def bad (x : Nat) := unary (DescentReview.Q.uniformFor falseSeq) x = 1

theorem bad_iff (x : Nat) : bad x ↔
    ∃ g p, Walk.input g p = x ∧ infer (Ctx.empty (g+2)) p = some falseSeq :=
  (DescentReview.Q.uniformFor_ok x _).trans (DescentReview.Read.raw_ok _ _)

theorem read_input (g : Nat) (p : Pf) :
    DescentReview.Read.checkRaw (Walk.input g p) = infer (Ctx.empty (g+2)) p := by
  rw [DescentReview.Read.checkRaw,Walk.input,decoded,DescentReview.Read.check,(DescentReview.Read.parse_ok p _).mpr rfl]
  rfl

-- The operational domain is graded Stock proofs of any sequent. Only the
-- false singleton has the special launch interpretation proved below.
def target : Target sig where
  source := admits
  contradiction := bad
  infer x := (DescentReview.Read.checkRaw x).map Walk.sequent
  ordinaryWitness := ⟨Walk.input 0 .botL,Walk.sequent ⟨[.bot],[]⟩,
    ⟨0,.botL,_,rfl,rfl⟩,by rw [read_input]; rfl⟩
  typed x z := ∃ g p, Walk.input g p = x ∧ z = Syntax.startSeed g (DescentReview.close01 p)
  enters z v := v = parts (begins z)
  step v _ w := w = parts (advance (rebuild v))
  belongs z v := v.2.1 = z
  waiting _ p := nomatch p
  owns _ _ p := nomatch p
  legalReply _ p := nomatch p
  consumed _ p := nomatch p
  finished _ _ := False
  edit _ p := nomatch p
  owed _ p := nomatch p
  observeEdit _ _ _ _ p := nomatch p
  normal _ _ := False

theorem admission : Capability.Derivation.SourceAdmissionExact target
    (fun x => (DescentReview.Read.checkRaw x).isSome) := by
  intro x
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨g,p,e,i⟩ := (DescentReview.Read.raw_ok _ _).mp h
    exact ⟨g,p,q,e,i⟩
  · rintro ⟨g,p,q,e,i⟩
    exact ⟨q,(DescentReview.Read.raw_ok _ _).mpr ⟨g,p,e,i⟩⟩

theorem contradictionAdmission : ContradictionAdmission target := by
  intro x h
  obtain ⟨g,p,e,ok⟩ := (bad_iff x).mp h
  exact ⟨g,p,falseSeq,e,ok⟩

theorem launch_exact (x : Nat) (h : bad x) : target.typed x (driver.compile x) := by
  obtain ⟨g,p,rfl,ok⟩ := (bad_iff x).mp h
  refine ⟨g,p,rfl,?_⟩
  exact (compiles DescentReview.Raw.run01 _).trans (DescentReview.Raw.seed_ok ok)

def fixed (g : Nat) : TransportSource sig where
  Proof := Pf
  Judgment := Seq
  admitted p := (infer (Ctx.empty (g+2)) p).isSome
  contradiction p := infer (Ctx.empty (g+2)) p = some falseSeq
  infer := infer (Ctx.empty (g+2))
  ordinaryWitness := ⟨.botL,_,rfl,rfl⟩
  normal _ _ := False

def pack (g : Nat) : SourceTranslation (fixed g) :=
  ⟨Walk.input g,Walk.sequent⟩

theorem commutes (g : Nat) : SourceInferenceCommutes (fixed g) target (pack g) :=
  fun p => congrArg (Option.map Walk.sequent) (read_input g p).symm

theorem injective (g : Nat) : SourceJudgmentInjective (fixed g) (pack g) :=
  fun j k e => (DescentReview.Read.readSeq_ok j).symm.trans ((congrArg DescentReview.Read.readSeq e).trans (DescentReview.Read.readSeq_ok k))

theorem admitted_iff (g : Nat) (p : Pf) :
    target.source (Walk.input g p) ↔ (fixed g).admitted p := by
  rw [← admission]
  change (DescentReview.Read.checkRaw _).isSome = true ↔ _
  rw [read_input]
  rfl

theorem preserves (g : Nat) : SourceAdmissionPreserved (fixed g) target (pack g) :=
  fun p => (admitted_iff g p).mpr

theorem reflects (g : Nat) : SourceAdmissionReflected (fixed g) target (pack g) :=
  fun p => (admitted_iff g p).mp

theorem bad_fixed (g : Nat) (p : Pf) :
    bad (Walk.input g p) ↔ (fixed g).contradiction p := by
  rw [bad,DescentReview.Q.uniformFor_ok,read_input]
  rfl

theorem bad_preserved (g : Nat) : SourceContradictionPreserved (fixed g) target (pack g) :=
  fun p => (bad_fixed g p).mpr

theorem preserves_lift (g k : Nat) (le : g ≤ k) :
    SourceAdmissionPreserved (fixed g) target ⟨Walk.input k,Walk.sequent⟩ := by
  intro p h
  obtain ⟨j,e⟩ := Option.isSome_iff_exists.mp h
  exact ⟨k,p,j,rfl,Support.liftCheck e (by omega)⟩

theorem bad_lift (g k : Nat) (le : g ≤ k) :
    SourceContradictionPreserved (fixed g) target ⟨Walk.input k,Walk.sequent⟩ :=
  fun p e => (bad_fixed k p).mpr (Support.liftCheck e (by omega))

/-- Raising the raw header preserves a checked contradiction, but even an
identity axiom can acquire a new admissible sort. -/
def unguarded : SourceTranslation (fixed 0) := ⟨Walk.input 1,Walk.sequent⟩

theorem no_reflection : ¬ SourceAdmissionReflected (fixed 0) target unguarded := by
  intro reflect
  have h := reflect (.id (.all .cls .bot)) ((admitted_iff 1 _).mpr rfl)
  exact Bool.false_ne_true h

theorem no_commutation : ¬ SourceInferenceCommutes (fixed 0) target unguarded := by
  intro commute
  have h := (commute (.id (.all .cls .bot))).trans ((commutes 1 _).symm)
  exact Bool.false_ne_true (congrArg Option.isSome h)

def choose (x n : Nat) := test (iterate Encoded.next) n (begins (launch x))

theorem chosen (x n : Nat) : choose x n = run (launch x) n :=
  runIterate _ _ _

theorem initialization : DriverInitialization driver choose := fun x => chosen x 0

/-- Physical meaning of the entire accumulator, including the stack
and reverse history, granted only for the given finite ready prefix. -/
theorem run_exact {g d} (b : Raw.Body g d) (n : Nat) (h : Ready b start n) :
    run (Encoded.seed b) n =
      Encoded.capture b (after b start n) (word b start n).reverse := by
  unfold run advance begins
  rw [Encoded.initSpec,Encoded.many _ _ _ _ h,List.append_nil]

theorem live_launch {g d} (b : Raw.Body g d) :
    driver.invariant 0 (begins (Encoded.seed b)) := by
  refine ⟨g,d,b,0,?_,rfl⟩
  intro j hj
  have : j = 0 := by omega
  subst j
  trivial

theorem valid_next : ValidityPreservation driver := by
  rintro _ _ _ y ⟨g,d,b,n,h,rfl⟩ e
  exact ⟨g,d,b,n+1,h,(Option.some.inj e).symm⟩

def point (w : Option Nat) : Nat := match w with | none => 0 | some x => x+1

theorem pair_inj (a b c d : Nat) (h : encode a b = encode c d) : a = c ∧ b = d := by
  have e := congrArg decode h
  rw [decoded,decoded] at e
  exact Prod.mk.inj e

theorem oneLabel (l r : Label sig) : l = r := by
  cases l <;> cases r <;> first | rfl | contradiction

def encoding : MachineEncoding sig Nat where
  source := id
  program := id
  state := id
  view v := encode v.1 (encode v.2.1 v.2.2)
  label _ := 0
  result := point
  rank := id
  updateInput x _ := encode x 0
  compareInput := encode
  chooseInput := encode
  labelInj l r _ := oneLabel l r
  resultInj := by intro x y; cases x <;> cases y <;> simp [point]
  updateInj x y l r e := ⟨(pair_inj _ _ _ _ e).1,oneLabel l r⟩
  compareInj := pair_inj

open Capability.Realization

def compileAny (P : PR 1) : NumericalCompile (driverFor P) abi encoding :=
  ⟨serialFast P,check_fastSerial _,denote_fastSerial _⟩

def compilePR : NumericalCompile driver abi encoding :=
  compileAny DescentReview.Raw.run01

def initPR : NumericalInit driver abi encoding :=
  ⟨serialFast (one Encoded.init DescentReview.Raw.run01),check_fastSerial _,fun _ =>
    (denote_fastSerial _ _).trans (Aperture.Code.runOne _ _ _)⟩

def viewPR : NumericalView driver abi encoding :=
  ⟨serialFast (pair (left (right (.proj 0))) (pair (left (.proj 0)) (right (right (.proj 0))))),
   check_fastSerial _,fun x => by
    rw [denote_fastSerial]
    simp only [clock_code,encoding,driver,driverFor,parts,id]⟩

def updatePR : NumericalUpdate driver abi encoding :=
  ⟨serialFast (inc (one Encoded.next Aperture.Code.first)),check_fastSerial _,fun x => by
    rw [denote_fastSerial]
    change unary _ (encode x.1 0) = unary Encoded.next x.1 + 1
    unfold unary
    rw [runInc,runOne]
    change unary Encoded.next (unary Aperture.Code.first (encode x.1 0)) + 1 = _
    rw [Aperture.Code.runFirst,decoded]
    rfl⟩

-- Recover the chronological history and both headers from the state
-- alone. The number of ticks is recovered from the packed word.
open Aperture.KB (Word)
def reversePR : PR 1 := two (revMap (.proj 0)) wordLengthPR (.proj 0)

theorem reverse_word (w : Word) :
    unary reversePR (Aperture.KB.pack w) = Aperture.KB.pack w.reverse := by
  unfold unary reversePR
  rw [runTwo]
  change test (revMap (.proj 0)) (unary wordLengthPR (Aperture.KB.pack w))
    (Aperture.KB.pack w) = _
  rw [wordLengthExact,runRevMap,show unary (.proj 0) = id from rfl,List.map_id]

def seatPR : PR 1 :=
  let seed := left (.proj 0)
  pair (left (right seed)) (inc (pair (left seed) (Walk.via reversePR (right (right (.proj 0))))))

theorem seat_exact {g d} (b : Raw.Body g d) (n : Nat) (h : Ready b start n) :
    unary seatPR (run (Encoded.seed b) n) = staticStage b n := by
  rw [run_exact b n h]
  simp only [seatPR,Encoded.capture,Encoded.seed,clock_code,reverse_word,List.reverse_reverse,
    staticStage,stage,Wide.seat,Wide.row]

theorem legal_stage {g d} (b : Raw.Body g d) (n : Nat) (h : Ready b start n) :
    literalHistories.legal (staticStage b n) :=
  (literalHistoryDecisions.legalExact _).mp
    (beq_iff_eq.mpr (doubleLegal (policyLegal b start n h)))

theorem strict_stage {g d} (b : Raw.Body g d) (n : Nat) (h : Ready b start (n+1)) :
    literalHistories.before (staticStage b (n+1)) (staticStage b n) :=
  (literalAllDecisions.lessExact _ _ trivial trivial).mp (beq_iff_eq.mpr (finiteTick b n h).2.2)

-- Different presentations change the marking program only.
def marking (O : Order Nat) (P : PR 1)
    (legal : ∀ {g d} (b : Raw.Body g d) n, Ready b start n →
      O.legal (unary P (staticStage b n)))
    (strict : ∀ {g d} (b : Raw.Body g d) n, Ready b start (n+1) →
      O.before (unary P (staticStage b (n+1))) (unary P (staticStage b n))) :
    RankSpec driver O where
  quote x := unary P (unary seatPR x)
  legal := by
    rintro _ ⟨g,d,b,n,h,rfl⟩
    rw [seat_exact b n h]
    exact legal b n h
  strict := by
    rintro _ _ _ y ⟨g,d,b,n,h,rfl⟩ e
    have t : Ready b start n := fun i hi => h i (Nat.lt_succ_of_lt hi)
    have ey : run (Encoded.seed b) (n+1) = y := Option.some.inj e
    rw [← ey,seat_exact b n t,seat_exact b (n+1) h]
    exact strict b n h

def markingPR {O : Order Nat} (P : PR 1) (legal strict) :
    NumericalQuote driver (marking O P legal strict) abi encoding :=
  ⟨serialFast (one P seatPR),check_fastSerial _,fun x =>
    (denote_fastSerial _ x).trans (runOne _ _ _)⟩

def clockQuote : NumericalQuote driver
    (marking literalHistories (.proj 0) (@legal_stage) (@strict_stage)) abi encoding :=
  ⟨serialFast seatPR,check_fastSerial _,fun x => denote_fastSerial _ x⟩

open OrdinalAnalysisAdapters.LaverTransfer (chart)
open Aperture.MarkerAddress.Graph (liftCodePR liftCodeExact liftLegal liftCompare)

theorem chartLegal {g d} (b : Raw.Body g d) (n : Nat) (h : Ready b start n) :
    chart.legal (unary liftCodePR (staticStage b n)) := by
  rw [liftCodeExact]
  exact liftLegal (legal_stage b n h)

theorem chartStrict {g d} (b : Raw.Body g d) (n : Nat) (h : Ready b start (n+1)) :
    chart.before (unary liftCodePR (staticStage b (n+1))) (unary liftCodePR (staticStage b n)) := by
  rw [liftCodeExact,liftCodeExact]
  have t : Ready b start n := fun i hi => h i (Nat.lt_succ_of_lt hi)
  exact (iff_of_eq (congrArg (· = true)
    (liftCompare (legal_stage b _ h) (legal_stage b n t)))).mpr (strict_stage b n h)

def laverQuote : NumericalQuote driver
    (marking chart liftCodePR (@chartLegal) (@chartStrict)) abi encoding :=
  markingPR _ _ _

open FiniteTrace.ClockNative (mark accepted fixedHistoryOrder)
open FiniteTrace.ClockNative.Coding (markerCode)
open FiniteTrace.ClockNative.Parity (literalAccepted marker_pack pack_nat pair_nat numericOrder)
open OrdinalAnalysisAdapters.CollapseProgram (embedding imageLegal)

theorem seat_eq (g d : Nat) (w : Word) :
    Wide.seat g d (Aperture.KB.pack w) = Aperture.PRA.seat g d (FiniteTrace.ClockNative.Parity.packN w) := by
  rw [Wide.seat,Wide.row,Aperture.PRA.seat,Aperture.PRA.consN,pair_nat,pair_nat,pack_nat]
  rfl

def path {g d} (b : Raw.Body g d) (n : Nat) (h : Ready b start n) :
    (fixedHistoryOrder g d).Carrier := by
  refine ⟨word b start n, (literalAccepted g d _).mp ?_⟩
  have e := doubleLegal (policyLegal b start n h)
  rw [seat_eq] at e
  change unary Wide.literalValid _ ≠ 0
  rw [e]
  decide

theorem collapse_exact {g d} (b : Raw.Body g d) (n : Nat) (h : Ready b start n) :
    unary markerCode (staticStage b n) = (embedding g d).embed (path b n h) := by
  rw [staticStage,stage,seat_eq]
  exact marker_pack g d (word b start n)

theorem collapseLegal {g d} (b : Raw.Body g d) (n : Nat) (h : Ready b start n) :
    numericOrder.legal (unary markerCode (staticStage b n)) := by
  rw [collapse_exact b n h]
  exact imageLegal _ _ _

theorem collapseStrict {g d} (b : Raw.Body g d) (n : Nat) (h : Ready b start (n+1)) :
    numericOrder.before (unary markerCode (staticStage b (n+1))) (unary markerCode (staticStage b n)) := by
  have t : Ready b start n := fun i hi => h i (Nat.lt_succ_of_lt hi)
  rw [collapse_exact b _ h,collapse_exact b n t]
  exact ((embedding g d).exact _ _).mpr (advances b n h).less

def collapseQuote : NumericalQuote driver
    (marking numericOrder markerCode (@collapseLegal) (@collapseStrict)) abi encoding :=
  markingPR _ _ _

open OrdinalAnalysisAdapters436.VerifiedClocks (unaryPair unaryPair_denote)
open Aperture.Code (eqIf runEq)
open Aperture.MarkerAddress (beforeCodePR)
open Aperture.MarkerAddress.Graph (interface)
open FiniteTrace.ClockNative.Parity (clockNativeDecision)

/-- Canonicalize a PR comparator's acceptance bit even on malformed input.
This is the exact Boolean result demanded by the machine encoding. -/
def comparePR (P : PR 2) : NumericalCompare abi encoding
    (fun a b => test P a b == 1) := by
  let yes : PR 1 := inc .zero
  refine ⟨serialFast (eqIf (unaryPair P) yes yes .zero),check_fastSerial _,?_⟩
  rintro ⟨a,b⟩
  rw [denote_fastSerial]
  unfold unary
  rw [runEq]
  change (if unary (unaryPair P) (encode a b) = 1 then 1 else 0 : Nat) =
    if test P a b == 1 then 1 else 0
  rw [← denote_fastSerial,unaryPair_denote,decodeFast_eq,decoded]
  simp only [beq_iff_eq]

def clockCompare : NumericalCompare abi encoding literalHistoryDecisions.lessCheck :=
  comparePR Wide.literal

def laverCompare : NumericalCompare abi encoding
    (fun a b => test (beforeCodePR interface 0) a b == 1) :=
  comparePR (beforeCodePR interface 0)

def collapseCompare : NumericalCompare abi encoding clockNativeDecision.lessCheck :=
  comparePR FiniteTrace.ClockNative.Raw.strictCode

def clockNumerical : NumericalSpec driver
    (marking literalHistories (.proj 0) (@legal_stage) (@strict_stage))
    abi encoding literalHistoryDecisions.lessCheck :=
  ⟨fun a b => literalAllDecisions.lessExact a b trivial trivial,
    compilePR,initPR,viewPR,updatePR,clockQuote,clockCompare⟩

def laverNumerical : NumericalSpec driver
    (marking chart liftCodePR (@chartLegal) (@chartStrict))
    abi encoding (fun a b => test (beforeCodePR interface 0) a b == 1) :=
  ⟨OrdinalAnalysisAdapters.LaverTransfer.compareMeaning,
    compilePR,initPR,viewPR,updatePR,laverQuote,laverCompare⟩

def collapseNumerical : NumericalSpec driver
    (marking numericOrder markerCode (@collapseLegal) (@collapseStrict))
    abi encoding clockNativeDecision.lessCheck :=
  ⟨OrdinalAnalysisAdapters.CollapseProgram.meaning,
    compilePR,initPR,viewPR,updatePR,collapseQuote,collapseCompare⟩

end StockDriver
