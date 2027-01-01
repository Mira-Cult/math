import OrdinalAnalysisAdaptersTransfer436.ReaderFragment
import NativeTerminalTrace
import NativeProofReaderRuntime

/-! Search terms · Stock WO | oracle slot | native CPS | chronological
selected steps | executable receipt | prefix extension | support trimming

The source is the finite Stock checker with its literal PR comparison.
Keep both the open CPS term and the launched native reader. Native ports
count chronological replies, with no charge for private reductions.
The scope ends at the native selected calculus, before any chart placement.
-/
set_option autoImplicit false
namespace NativeCompilation
open OrdinalAnalysis OrdinalAnalysis.Operational Capability.Reduction
open NativeLongAsk (Term Value Selected isValue verifyStep chooseStep stepResult
  sourceMode mode_selected mode_total)
open NativeQuery.NativeStreamTrace (Trace traceTrans indexMono)
open NativeQuery.NativeTerminalTrace (selectedDet silentReplyExclusive valueNoStep)
open StockReader (Request Source admitted trim same)
open Aperture.Tier.Source.Target (Input read?)
open Z3Source

/-- Strengthen SelectedReceipt.verifyComplete to the actual deterministic
choice of the certificate at a specified observation. -/
theorem chosen {t o u} (h : Selected t o u) :
    ∃ c, chooseStep o t = some c ∧ verifyStep t c = some ⟨o,⟨u,h⟩⟩ := by
  induction h with
  | beta hv =>
    refine ⟨.beta,?_⟩
    cases hv <;> simp [chooseStep,verifyStep,isValue]
  | typeBeta =>
    exact ⟨.typeBeta,by simp [chooseStep,verifyStep,isValue]⟩
  | reply n hv =>
    refine ⟨.reply n,?_⟩
    cases hv <;> simp [chooseStep,verifyStep,isValue]
  | appL h ih =>
    obtain ⟨c,hc,e⟩ := ih
    exact ⟨.appL c,by simp [chooseStep,h.notValue,hc,verifyStep,e]⟩
  | appR hv h ih =>
    obtain ⟨c,hc,e⟩ := ih
    refine ⟨.appR c,?_⟩
    rename_i f _ _ _
    have v : isValue f = true := by cases hv <;> rfl
    simp [chooseStep,v,h.notValue,hc,verifyStep,e]
  | spec h ih =>
    obtain ⟨c,hc,e⟩ := ih
    exact ⟨.spec c,by simp [chooseStep,h.notValue,hc,verifyStep,e]⟩
  | ask h ih =>
    obtain ⟨c,hc,e⟩ := ih
    exact ⟨.ask c,by simp [chooseStep,h.notValue,hc,verifyStep,e]⟩

def reduce (t : Term) (o : Option Nat) : Option Term := do
  let c ← chooseStep o t
  let (l,u) ← stepResult t c
  if l = o then some u else none

theorem reduces (t : Term) (o : Option Nat) (u : Term) :
    reduce t o = some u ↔ Selected t o u := by
  constructor
  · intro h
    cases e : chooseStep o t with
    | none => simp [reduce,e] at h
    | some c =>
      cases a : stepResult t c with
      | none => simp [reduce,e,a] at h
      | some v =>
        obtain ⟨l,v⟩ := v
        by_cases eq : l = o
        · subst l
          have k : v = u := by simpa [reduce,e,a] using h
          subst v
          exact NativeLongAsk.stepResult_sound a
        · simp [reduce,e,a,eq] at h
  · intro h
    obtain ⟨c,e,a⟩ := chosen h
    simp [reduce,e,stepResult,a]

/-- Already consumed replies determine the run so far. -/
theorem samePrefix {r i t j u} (h : Trace r i t j u) (s : Nat → Nat)
    (eq : ∀ a, a < j → r a = s a) : Trace s i t j u := by
  induction h with
  | refl => exact .refl _ _
  | silent e _ ih => exact .silent e (ih eq)
  | ask e h ih =>
    rw [eq _ (indexMono h)] at e
    exact .ask e (ih eq)

/-- A finite run for a given stream is a prefix of any run of the
same stream ending in a value. -/
theorem suffix {r i t j u} (h : Trace r i t j u) {k v}
    (run : Trace r i t k v) (done : Value v) : Trace r j u k v := by
  induction h with
  | refl => exact run
  | silent e _ ih =>
    cases run with
    | refl => exact False.elim (valueNoStep done e)
    | silent f rest =>
      cases selectedDet e f
      exact ih rest
    | ask f _ => exact False.elim (silentReplyExclusive e f)
  | ask e _ ih =>
    cases run with
    | refl => exact False.elim (valueNoStep done e)
    | silent f _ => exact False.elim (silentReplyExclusive f e)
    | ask f rest =>
      cases selectedDet e f
      exact ih rest

structure Image where
  grade : Nat
  core : Term
  closed : Term

structure Frame where
  program : Image
  index : Nat
  term : Term

abbrev sig : Signature where
  Source := Source
  Judgment := Seq
  Program := Option Image
  View := Option Frame
  State := Option Frame
  Arm := Unit
  Port := Nat
  Reply := Nat

def root (b : Image) : Frame := ⟨b,0,b.closed⟩

def links (w : Option Image) (s : Option Frame) :=
  ∃ f, s = some f ∧ w = some f.program

def reachable : Option Frame → Prop
  | some f => ∃ r, Trace r 0 f.program.closed f.index f.term
  | none => False

def waiting : Option Frame → Nat → Prop
  | some f,i => sourceMode f.term = 2 ∧ f.index = i
  | none,_ => False

def consumed : Option Frame → Nat → Prop
  | some f,i => i < f.index
  | none,_ => False

def done : Option Frame → Prop
  | some f => Value f.term
  | none => False

inductive Move : Option Frame → Label sig → Option Frame → Prop where
  | silent (b : Image) (i : Nat) {t u} (e : Selected t none u) :
      Move (some ⟨b,i,t⟩) (.quiet ()) (some ⟨b,i,u⟩)
  | reply (b : Image) (i n : Nat) {t u} (e : Selected t (some n) u) :
      Move (some ⟨b,i,t⟩) (.answer i n) (some ⟨b,i+1,u⟩)

def update : Option Frame → Label sig → Option (Option Frame)
  | some ⟨b,i,t⟩,.quiet _ => (reduce t none).map fun u => some ⟨b,i,u⟩
  | some ⟨b,i,t⟩,.answer j n =>
    if i = j then (reduce t (some n)).map fun u => some ⟨b,i+1,u⟩ else none
  | none,_ => none

theorem moves (x : Option Frame) (l : Label sig) (y : Option Frame) :
    update x l = some y ↔ Move x l y := by
  constructor
  · intro e
    match x,l with
    | some ⟨b,i,t⟩,.quiet () =>
      obtain ⟨u,h,rfl⟩ := Option.map_eq_some_iff.mp e
      exact .silent b i ((reduces _ _ _).mp h)
    | some ⟨b,i,t⟩,.answer j n =>
      rw [update] at e
      split at e
      · next h =>
        subst j
        obtain ⟨u,k,rfl⟩ := Option.map_eq_some_iff.mp e
        exact .reply b i n ((reduces _ _ _).mp k)
      · contradiction
    | none,_ => contradiction
  · intro e
    cases e with
    | silent _ _ h => simp [update,(reduces _ _ _).mpr h]
    | reply _ _ _ h => simp [update,(reduces _ _ _).mpr h]

theorem keep {w x l y} (h : links w x ∧ reachable x) (e : Move x l y) :
    links w y ∧ reachable y := by
  cases e with
  | silent b i a =>
    obtain ⟨⟨_,k,hw⟩,r,run⟩ := h
    cases Option.some.inj k
    exact ⟨⟨_,rfl,hw⟩,r,traceTrans run (.silent a (.refl _ _))⟩
  | reply b i n a =>
    obtain ⟨⟨_,k,hw⟩,r,run⟩ := h
    cases Option.some.inj k
    let s := fun j => if i = j then n else r j
    have run' := samePrefix run s (by intro j hj; exact (ite_eq_right (Nat.ne_of_gt hj)).symm)
    have atI : s i = n := ite_eq_left rfl
    rw [← atI] at a
    exact ⟨⟨_,rfl,hw⟩,s,traceTrans run' (.ask a (.refl _ _))⟩

section Execution
variable {valid : Source → Image → Prop}
  (C : CheckedCompiler Source (fun _ => Image) admitted valid)

def certified (ok : Source → Image → Prop) (s : Option Frame) :=
  reachable s ∧ ∃ p b, links (some b) s ∧ ok p b

theorem fromOrigin {p s} (h : links (C.compile p) s ∧ reachable s) : certified valid s := by
  obtain ⟨f,e,hw⟩ := h.1
  exact ⟨h.2,p,f.program,⟨f,e,rfl⟩,C.sound p _ hw⟩

def machine : Machine sig where
  compile := C.compile
  init p := (C.compile p).map root
  view := id
  update := update
  valid := certified valid
  invariant p s := links (C.compile p) s ∧ reachable s

def target : Operational.Target sig where
  source := admitted
  contradiction := StockReader.goal.contradiction
  infer := StockReader.goal.infer
  ordinaryWitness := StockReader.goal.ordinaryWitness
  typed p w := ∃ b, w = some b ∧ valid p b
  enters w s := s = w.map root ∧ reachable s
  step := Move
  waiting := waiting
  owns w s i := links w s ∧ waiting s i
  legalReply s i _ := waiting s i
  finished s q := links (C.compile q) s ∧ done s
  belongs := links
  consumed := consumed
  edit _ _ _ := False
  owed _ _ _ := False
  normal p q := C.compile p = C.compile q
  observeEdit _ _ _ _ _ _ _ := False

theorem entry : CompilationSpec (target C) (machine C) := by
  constructor
  intro p hp
  obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp ((C.exact p).mpr hp)
  refine ⟨⟨b,e,C.sound p b e⟩,rfl,?_⟩
  change reachable ((C.compile p).map root)
  rw [e]
  exact ⟨fun _ => 0,.refl _ _⟩

theorem certificate : CertificateSpec (target C) (machine C) where
  initial p hp := by
    obtain ⟨⟨b,e,_⟩,_,h⟩ := (entry C).total p hp
    have k : links (C.compile p) ((machine C).init p) ∧ reachable ((machine C).init p) :=
      ⟨⟨root b,congrArg (Option.map root) e,e⟩,h⟩
    exact ⟨k,fromOrigin C k⟩
  preserved _ _ _ _ h e :=
    let k := keep h ((moves _ _ _).mp e)
    ⟨k,fromOrigin C k⟩

theorem correspondence : CorrespondenceSpec (target C) (machine C) where
  actual _ _ h := h.1
  forward _ _ _ _ _ e := (moves _ _ _).mp e
  complete _ _ _ _ h e :=
    let k := keep h e
    ⟨_,(moves _ _ _).mpr e,k,fromOrigin C k,rfl⟩
  noFakeReply := by
    intro p s port n y h e
    change Move s (.answer port n) y at e
    cases e with
    | reply b i n a =>
      have wait := mode_selected a
      exact ⟨⟨wait,rfl⟩,⟨h.1,wait,rfl⟩,⟨wait,rfl⟩,Nat.lt_irrefl _,Nat.lt_succ_self _⟩
  keepsConsumed := by
    intro p s l y i _ e u
    change Move s l y at e
    cases e with
    | silent => exact u
    | reply => exact Nat.lt_succ_of_lt u
  allReplies := by
    intro p s port n _ h _
    change waiting s port at h
    match s with
    | none => contradiction
    | some ⟨b,i,t⟩ =>
      obtain ⟨wait,rfl⟩ := h
      obtain ⟨u,a⟩ := mode_total t (some n) wait
      exact ⟨_,Move.reply b i n a⟩

theorem progressOfTerminal
    (terminal : ∀ p b, valid p b → ∀ r, ∃ j v, Trace r 0 b.closed j v ∧ Value v) :
    RuntimeProgress (target C) (machine C) := by
  intro p x h
  obtain ⟨⟨⟨b,i,t⟩,rfl,hw⟩,r,run⟩ := h
  obtain ⟨j,v,full,done⟩ := terminal p b (C.sound p b hw) r
  cases suffix run full done with
  | refl => exact .inr (.inr ⟨p,⟨_,rfl,hw⟩,done⟩)
  | silent a _ => exact .inl ⟨(),_,Move.silent b i a⟩
  | ask a _ => exact .inr (.inl ⟨i,mode_selected a,rfl⟩)

def supplied (r : Nat → Nat) : Label sig → Prop
  | .quiet _ => True
  | .answer i n => n = r i

theorem replay (b : Image) {r i t j u} (h : Trace r i t j u) :
    ∃ ls, Operational.Trace (target C) (some ⟨b,i,t⟩) ls (some ⟨b,j,u⟩) ∧
      ∀ l ∈ ls, supplied r l := by
  induction h with
  | refl => exact ⟨[],.nil _,by simp⟩
  | @silent i _ _ _ _ a _ ih =>
    obtain ⟨ls,tr,ok⟩ := ih
    refine ⟨.quiet () :: ls,.cons (Move.silent b i a) tr,?_⟩
    exact List.forall_mem_cons.mpr ⟨trivial,ok⟩
  | @ask i _ _ _ _ a _ ih =>
    obtain ⟨ls,tr,ok⟩ := ih
    refine ⟨.answer i (r i) :: ls,.cons (Move.reply b i _ a) tr,?_⟩
    exact List.forall_mem_cons.mpr ⟨rfl,ok⟩

end Execution

/-- Fixed-ceiling Stock derivations of the indicated WO sequent. -/
def fixed (g : Nat) : TransportSource sig where
  Proof := Request
  Judgment := Seq
  admitted := (StockReader.fixed g).admitted
  contradiction := (StockReader.fixed g).contradiction
  infer := (StockReader.fixed g).infer
  normal p q := p.1 = q.1 ∧ (StockReader.fixed g).admitted q
  ordinaryWitness := (StockReader.fixed g).ordinaryWitness

def tag (g : Nat) : SourceTranslation (fixed g) :=
  ⟨fun p => (trim g p.2,p),id⟩

theorem trimmed (g : Nat) (p : Request) :
    admitted (trim g p.2,p) ↔ (fixed g).admitted p := by
  change infer (Ctx.empty (trim g p.2)) p.2 = _ ↔ _
  rw [same]
  rfl

/-- Valid traces determine the entire requested reply prefix, including
both values in the failing comparison. -/
theorem terminalResult {r i t j u} (h : Trace r i t j u) {k v}
    (run : Trace r i t k v) (hu : Value u) (hv : Value v) : j = k ∧ u = v := by
  cases suffix h run hv with
  | refl => exact ⟨rfl,rfl⟩
  | silent a _ | ask a _ => exact False.elim (valueNoStep hu a)

open NativeLongAsk (CN)
open NativeLongAsk.FinitePlan.Numeric (RawTypedFwd tmScoped)
open NativeQuery.AddressedTypeTranslation (context M)

/-- The core may access only its numerical oracle slot. The application
of the chronological oracle together with the final fill is closed. -/
def TypedAt (n : Nat) (b : Image) :=
  2 ≤ n ∧ b.grade = n-2 ∧
    RawTypedFwd (n-2+2) (context (n-2) []) [.arr CN (M CN)] b.core (M CN) ∧
    RawTypedFwd n (fun _ => 0) [] b.closed CN ∧ tmScoped 0 0 b.closed

def restricted (g : Nat) (p : Request) (w : Option Image) :=
  ∃ b, w = some b ∧ TypedAt (trim g p.2) b ∧
    b.grade ≤ g ∧ b.grade ≤ Support.level p.2 - 2

theorem bound (g : Nat) (p : Request) (b : Image)
    (h : TypedAt (trim g p.2) b) : restricted g p (some b) := by
  refine ⟨b,rfl,h,?_⟩
  rw [h.2.1]
  unfold trim
  omega

/-- An accessible source term gives accessibility of all chronological
machine moves, including every permitted reply, at every initial index. -/
def stepRel (y x : Option Frame) := ∃ l, update x l = some y

theorem liftAccess {down : Term → Term → Prop}
    (one : ∀ {t o u}, Selected t o u → down u t)
    {t : Term} (acc : Acc down t) (b : Image) (i : Nat) :
    Acc stepRel (some ⟨b,i,t⟩) := by
  induction acc generalizing i with
  | intro t _ ih =>
    constructor
    rintro y ⟨l,e⟩
    cases (moves _ _ _).mp e with
    | silent _ _ a => exact ih _ (one a) i
    | reply _ _ _ a => exact ih _ (one a) (i+1)

open NativeQuery.AddressedCPSCompiler (compiledSource nativeCPS)
open NativeQuery.NativeChronologicalOracle (proofReader)
open NativeQuery.NativeReaderClosedness (readerClosed)
open Aperture.Tier.Native.Ask.Static (twoSorts)

def emit {n} (i : Input n) : Image :=
  ⟨n-2,(compiledSource i).term,(proofReader i).term⟩

def compile (s : Source) : Option Image :=
  (read? s.1 s.2.1 s.2.2).map emit

def Valid (s : Source) (b : Image) :=
  TypedAt s.1 b ∧ ∃ i : Input s.1, i.code = s.2.1 ∧ i.proof = s.2.2 ∧ b = emit i

theorem domain : CompilerExactDomain admitted compile := by
  intro s
  unfold compile read? admitted
  split <;> simp_all

theorem sound : CompilerOutputSound Valid compile := by
  intro s b h
  obtain ⟨i,ok,rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨⟨twoSorts i,rfl,nativeCPS i,readerClosed i⟩,i,?_⟩
  unfold read? at ok
  split at ok
  · cases Option.some.inj ok
    exact ⟨rfl,rfl,rfl⟩
  · contradiction

def compiler : CheckedCompiler Source (fun _ => Image) admitted Valid :=
  ⟨compile,domain,sound⟩

abbrev reader := machine compiler
abbrev goal := target compiler

theorem preserves (g : Nat) : SourceAdmissionPreserved (fixed g) goal (tag g) :=
  fun p => (trimmed g p).mpr

theorem reflects (g : Nat) : SourceAdmissionReflected (fixed g) goal (tag g) :=
  fun p => (trimmed g p).mp

theorem inference (g : Nat) : SourceInferenceCommutes (fixed g) goal (tag g) :=
  StockReader.inference g

theorem restricts (g : Nat) :
    FragmentPreservingCompilation (fixed g) reader (tag g) (restricted g) := by
  refine Transport.fragment_of_checked (T := goal) (valid := Valid)
    compiler (fun _ => some) (fun _ _ h => h) (preserves g) _ ?_
  exact fun p b _ h => bound g p b h.1

theorem accessible (s : Source) (hs : admitted s) :
    Capability.Reduction.RootedAccessibility stepRel (reader.init s) := by
  obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp ((domain s).mpr hs)
  obtain ⟨⟨hk,_,_,ht,hsc⟩,_⟩ := sound s b e
  have a := NativeQuery.NativeSourceReceiptExact.typedAcc hk b.closed CN ht hsc
  change Operational.RootedAccessibility stepRel ((compile s).map root)
  rw [e]
  exact ⟨liftAccess (fun h => ⟨_,h⟩) a b 0⟩

theorem checkExact : Capability.Derivation.SourceAdmissionExact goal
    (fun s => (compile s).isSome) := domain
theorem compiledTyping : CompiledTyping goal reader := typed_ofCompilationSpec (entry compiler)
theorem compiledEntry : CompiledEntry goal reader := entry_ofCompilationSpec (entry compiler)
theorem starts : InitialInvariant goal reader := initialInvariant_ofCertificate (certificate compiler)
theorem initialValid : InitialValidity goal reader := initialValidity_ofCertificate (certificate compiler)
theorem keepsInvariant : InvariantPreservation reader := invariant_ofCertificate (certificate compiler)
theorem keepsValid : ValidityPreservation reader := validity_ofCertificate (certificate compiler)
theorem belongs : RuntimeCorrespondence goal reader := runtime_ofCorrespondence (correspondence compiler)
theorem forward : StepSimulationForward goal reader := forward_ofCorrespondence (correspondence compiler)
theorem complete : StepSimulationComplete goal reader := complete_ofCorrespondence (correspondence compiler)
theorem nextPort : ReplyAtWaitingPort goal reader := waiting_ofCorrespondence (correspondence compiler)
theorem owns : ReplyOwnership goal reader := ownership_ofCorrespondence (correspondence compiler)
theorem legal : ReplyLegality goal reader := replyLegal_ofCorrespondence (correspondence compiler)
theorem fresh : ReplyFreshness goal reader := replyFresh_ofCorrespondence (correspondence compiler)
theorem consumes : ReplyConsumption goal reader := replyConsumed_ofCorrespondence (correspondence compiler)
theorem monotone : ConsumptionMonotone goal reader := keepsConsumed_ofCorrespondence (correspondence compiler)
theorem allAnswers : EveryLegalReply goal reader := allReplies_ofCorrespondence (correspondence compiler)

open NativeQuery.NativeProofReaderRuntime (proofReaderTerminal)
open NativeQuery.NativeChronologicalRuntime (PrefixOK)
open NativeQuery.NativeSelectedSemantics (ShapeNumValue)

def First (p : Source) (r : Nat → Nat) (j : Nat) (u : Term) :=
  2 ≤ j ∧ PrefixOK p.2.1 r (j-1) ∧
    Aperture.Bridge.test p.2.1 (r (j-1)) (r (j-2)) ≠ 1 ∧ ShapeNumValue (j-2) u

theorem terminal {p b} (h : Valid p b) (r : Nat → Nat) :
    ∃ j u, Trace r 0 b.closed j u ∧ First p r j u := by
  obtain ⟨_,i,e,_,rfl⟩ := h
  unfold First
  rw [← e]
  exact proofReaderTerminal i r

theorem progress : RuntimeProgress goal reader := by
  apply progressOfTerminal compiler
  intro p b h r
  obtain ⟨j,u,tr,fin⟩ := terminal h r
  exact ⟨j,u,tr,fin.2.2.2.value⟩

/-- Every stream reaches a value after exactly the prefix through its
first failed comparison. In particular actual answer ports are reached. -/
theorem executes (p : Source) (h : admitted p) (r : Nat → Nat) :
    ∃ b ls j u, compile p = some b ∧
      Operational.Trace goal (reader.init p) ls (some ⟨b,j,u⟩) ∧
      (∀ l ∈ ls, supplied r l) ∧ First p r j u := by
  obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp ((domain p).mpr h)
  obtain ⟨j,u,tr,fin⟩ := terminal (sound p b e) r
  obtain ⟨ls,run,ok⟩ := replay compiler b tr
  refine ⟨b,ls,j,u,e,?_,ok,fin⟩
  change Operational.Trace goal ((compile p).map root) ls _
  rw [e]
  exact run

theorem project {r x ls y} (h : Operational.Trace goal x ls y)
    (ok : ∀ l ∈ ls, supplied r l) (b : Image) (i : Nat) (t : Term)
    (hx : x = some ⟨b,i,t⟩) :
    ∃ j u, y = some ⟨b,j,u⟩ ∧ Trace r i t j u := by
  induction h generalizing i t with
  | nil => exact ⟨_,_,hx,.refl _ _⟩
  | cons e _ ih =>
    obtain ⟨now,tail⟩ := List.forall_mem_cons.mp ok
    subst_vars
    change Move _ _ _ at e
    cases e with
    | silent _ _ a =>
      obtain ⟨j,u,eq,run⟩ := ih tail _ _ rfl
      exact ⟨_,_,eq,.silent a run⟩
    | reply _ _ n a =>
      change n = _ at now
      subst n
      obtain ⟨j,u,eq,run⟩ := ih tail _ _ rfl
      exact ⟨_,_,eq,.ask a run⟩

/-- No other completed run of the same stream can report a different
answer, even up to observational numeral representation. -/
theorem everyTerminal {p r ls y} (hp : admitted p)
    (h : Operational.Trace goal (reader.init p) ls y)
    (ok : ∀ l ∈ ls, supplied r l) (d : done y) :
    ∃ b j u, compile p = some b ∧ y = some ⟨b,j,u⟩ ∧ First p r j u := by
  obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp ((domain p).mpr hp)
  have hx : reader.init p = some (root b) := congrArg (Option.map root) e
  obtain ⟨j,u,eq,run⟩ := project h ok b 0 b.closed hx
  obtain ⟨k,v,tr,fin⟩ := terminal (sound p b e) r
  rw [eq] at d
  obtain ⟨rfl,rfl⟩ := terminalResult run tr d fin.2.2.2.value
  exact ⟨b,j,u,e,eq,fin⟩

end NativeCompilation
