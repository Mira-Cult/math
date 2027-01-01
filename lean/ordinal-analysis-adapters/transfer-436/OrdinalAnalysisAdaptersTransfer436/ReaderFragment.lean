import OrdinalAnalysis.FragmentTransfer
import GradedClocks.SourceReader
import ArithmeticCalculus.Support

/-! Search terms · Stock WO | type scan | launch budget | fixed-sort restriction

A source is the literal finite-sort checker input with a requested PR
comparison. Compile to a graded raw body, preserving its dependent indices.
The run below uses the published raw instruction semantics. The counter
numbers successful external replies only. There is no source edit protocol
or claim about the position of this reader in the physical clock.
-/
set_option autoImplicit false
namespace StockReader
open OrdinalAnalysis OrdinalAnalysis.Operational
open Z3Source Aperture.Graded Aperture.Tier Aperture.Tier.Source.Target
open Capability.Reduction

abbrev Request := Aperture.Bridge.PR 2 × Pf
abbrev Source := Nat × Request

def admitted (s : Source) :=
  infer (Ctx.empty s.1) s.2.2 = some ⟨[],[Aperture.Bridge.WO (Aperture.Formula.formula s.2.1)]⟩

-- The two-sort nonemptiness test of graded-clocks/tests/SourceAdmission.lean,
-- checked again here so the adapter depends on no test modules.
namespace Example
open Aperture.LK
def pairCode (i x : N) : N :=
  fun g => .add (.mul (.add (i g) (x g)) (.add (i g) (x g))) (i g)
def value (g : R) (i x : N) := mem (pairCode i x) g
def total (g : R) := allN fun i => someN (value g i)
def unique (g : R) := allN fun i => allN fun x => allN fun y =>
  thenF (both (value g i x) (value g i y)) (eq x y)
def bad (g : R) (i x y : N) :=
  both (value g i x) (both (value g (s i) y) (no (eq (s z) z)))
def proofBuilder : D :=
  realI fun g => given (both (total g) (unique g)) fun h =>
    save (fst h) fun t =>
      exE (atN t z) fun x hx =>
        exE (atN t (s z)) fun y hy =>
          exI (fun i => someN fun u => someN fun v => bad g i u v) z
            (exI (fun u => someN fun v => bad g z u v) x
              (exI (bad g z x) y (pair hx (pair hy (atN (pa .succNeZero) z)))))

def code : Aperture.Bridge.PR 2 := .zero
def goal := Aperture.Bridge.WO (Aperture.Formula.formula code)
def proof : Pf := closed proofBuilder

theorem checked : infer (Ctx.empty 2) proof = some ⟨[], [goal]⟩ := by decide
theorem accepts (g : Nat) : admitted (g+2,code,proof) :=
  Support.liftCheck checked (by omega)
end Example

structure Image where
  grade : Nat
  width : Nat
  body : Raw.Body grade width

def emit {n : Nat} (i : Input n) : Image :=
  ⟨Factor.used (typed i).proof,(budget i).2,Raw.annotate (program i) (fits i)⟩

def compile (s : Source) : Option Image :=
  (read? s.1 s.2.1 s.2.2).map emit

def Valid (s : Source) (b : Image) : Prop :=
  b.grade ≤ ceiling s.1 ∧ Clean (Raw.rules b.body) start ∧
    ∃ i : Input s.1, i.code = s.2.1 ∧ i.proof = s.2.2 ∧ b = emit i ∧
      Aperture.Failure.Exact (Aperture.Bridge.test s.2.1) (tree i false) ∧
      ∀ pulse, Aperture.Tree.Below (tree i pulse) (cap b.grade b.width pulse)

theorem domain : CompilerExactDomain admitted compile := by
  intro s
  unfold compile read? admitted
  split <;> simp_all

theorem validAt {n : Nat} (i : Input n) : Valid (n,i.code,i.proof) (emit i) := by
  unfold Valid
  dsimp only [emit]
  refine ⟨Nat.le_trans (Nat.le_of_eq (gradeEq i)) (gradeBound i),
    (funded i).1,i,rfl,rfl,rfl,first i,?_⟩
  change ∀ pulse, Aperture.Tree.Below (tree i pulse)
    (cap (Factor.used (typed i).proof) (budget i).2 pulse)
  rw [gradeEq]
  exact (funded i).2.2

theorem sound : CompilerOutputSound Valid compile := by
  intro s b h
  unfold compile read? at h
  split at h
  · next ok =>
      let i : Input s.1 := ⟨s.2.1, s.2.2, ok⟩
      have e : emit i = b := Option.some.inj h
      subst b
      exact validAt i
  · contradiction

def compiler : CheckedCompiler Source (fun _ => Image) admitted Valid :=
  ⟨compile,domain,sound⟩

def cost {n : Nat} (i : Input n) :=
  max (Native.Ask.libraryCost false (Aperture.Pure.Online.library i.code))
    (Native.Ask.live (oracle i).typed)

theorem staticWidth : Capability.Resource.StaticWidth admitted
    (fun s => ((read? s.1 s.2.1 s.2.2).map cost).getD 0)
    (fun s => ((compile s).map Image.width).getD 0)
    (fun r => 3 * (8*r+35) + 6) := by
  constructor
  intro s h
  unfold compile read?
  unfold admitted at h
  rw [dite_eq_left h]
  let i : Input s.1 := ⟨s.2.1, s.2.2, h⟩
  change (budget i).2 ≤ 3 * (8 * cost i + 35) + 6
  apply Nat.le_trans (widthRange i).2
  unfold cost
  omega

structure Frame where
  image : Image
  index : Nat
  state : Raw.Config image.grade image.width

abbrev sig : Signature where
  Source := Source
  Judgment := Seq
  Program := Option Image
  View := Option Frame
  State := Option Frame
  Arm := Unit
  Port := Nat
  Reply := Nat

def root (b : Image) : Frame := ⟨b,0,start⟩

def safe : Option Frame → Prop
  | none => False
  | some x => Clean (Raw.rules x.image.body) x.state ∧ Watching x.image.width x.state

def links (b : Option Image) (s : Option Frame) := ∃ x, s = some x ∧ b = some x.image

def invariant (p : Source) (s : Option Frame) := links (compile p) s ∧ safe s

inductive Move : Option Frame → Label sig → Option Frame → Prop where
  | silent (b : Image) (j x op k a) (h : Raw.visible op = false) :
      Move (some ⟨b,j,.run x (op::k)⟩) (.quiet ())
        (some ⟨b,j,step (Raw.rules b.body) x k a op⟩)
  | reply (b : Image) (j x op k a) (h : Raw.visible op = true) :
      Move (some ⟨b,j,.run x (op::k)⟩) (.answer j a)
        (some ⟨b,j+1,step (Raw.rules b.body) x k a op⟩)

def update : Option Frame → Label sig → Option (Option Frame)
  | some ⟨b,j,.run x (op::k)⟩, .quiet _ =>
    if Raw.visible op then none else some (some ⟨b,j,step (Raw.rules b.body) x k 0 op⟩)
  | some ⟨b,j,.run x (op::k)⟩, .answer port a =>
    if Raw.visible op && port == j then some (some ⟨b,j+1,step (Raw.rules b.body) x k a op⟩) else none
  | _, _ => none

def reader : Machine sig where
  compile := compile
  init p := (compile p).map root
  view := id
  update := update
  valid := safe
  invariant := invariant

theorem agrees (x : Option Frame) (l : Label sig) (y : Option Frame) :
    update x l = some y ↔ Move x l y := by
  constructor
  · intro h
    match x,l with
    | some ⟨b,j,.run z (op::k)⟩, .quiet () =>
      simp only [update] at h
      split at h
      · contradiction
      · next e => cases h; exact .silent b j z op k 0 (Bool.eq_false_iff.mpr e)
    | some ⟨b,j,.run z (op::k)⟩, .answer port a =>
      simp only [update] at h
      split at h
      · next e =>
        simp only [Bool.and_eq_true,beq_iff_eq] at e
        cases h
        rw [e.2]
        exact .reply b j z op k a e.1
      · contradiction
    | none,_ | some ⟨_,_,.blocked⟩,_ | some ⟨_,_,.run _ []⟩,_ => cases l <;> contradiction
  · intro h
    cases h with
    | silent b j z op k a e =>
      rw [Realize.silentStep z op k a e]
      simp [update,e]
    | reply b j z op k a e => simp [update,e]

def waiting : Option Frame → Nat → Prop
  | some ⟨_,j,.run _ (op::_)⟩, i => Raw.visible op = true ∧ i = j
  | _, _ => False

def consumed : Option Frame → Nat → Prop
  | some x, i => i < x.index
  | none, _ => False

def done : Option Frame → Prop
  | some ⟨b,_,.run v []⟩ => Delivered b.width v
  | _ => False

-- The target is the WO reader, without proof edits. Its terminal test
-- requires delivery and the requested proof's emitted program.
def goal : Operational.Target sig where
  source := admitted
  contradiction p := infer (Ctx.empty p.1) p.2.2 = some ⟨[],[]⟩
  infer p := Z3Source.infer (Ctx.empty p.1) p.2.2
  ordinaryWitness := ⟨(2,Example.code,Example.proof), ⟨[],[Example.goal]⟩,
    Example.checked, Example.checked⟩
  typed p w := ∃ b, w = some b ∧ Valid p b
  enters w s := s = w.map root ∧ safe s
  step := Move
  waiting := waiting
  owns w s i := links w s ∧ waiting s i
  legalReply s i _ := waiting s i
  finished s q := links (compile q) s ∧ done s
  belongs := links
  consumed := consumed
  edit _ _ _ := False
  owed _ _ _ := False
  normal p q := compile p = compile q
  observeEdit _ _ _ _ _ _ _ := False

def fixed (g : Nat) : TransportSource sig where
  Proof := Request
  Judgment := Seq
  admitted p := Z3Source.infer (Ctx.empty (g+2)) p.2 =
    some ⟨[],[Aperture.Bridge.WO (Aperture.Formula.formula p.1)]⟩
  contradiction p := Z3Source.infer (Ctx.empty (g+2)) p.2 = some ⟨[],[]⟩
  infer p := Z3Source.infer (Ctx.empty (g+2)) p.2
  normal p q := compile (g+2,p) = compile (g+2,q)
  ordinaryWitness := ⟨(Example.code,Example.proof),_,Example.accepts g,Example.accepts g⟩

-- Drop unused sorts before compiling. Never enlarge a malformed proof's
-- context to its support level, which might make it accepted.
def trim (g : Nat) (p : Pf) := min (g+2) (Support.level p)

def tag (g : Nat) : SourceTranslation (fixed g) :=
  ⟨fun p => (trim g p.2,p),id⟩

theorem same (g : Nat) (p : Pf) :
    infer (Ctx.empty (trim g p)) p = infer (Ctx.empty (g+2)) p := by
  unfold trim
  rcases Nat.le_total (g+2) (Support.level p) with h|h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, Support.above p _ h]
    rfl

theorem preserves (g : Nat) : SourceAdmissionPreserved (fixed g) goal (tag g) := by
  intro p h
  change infer (Ctx.empty (trim g p.2)) p.2 = _
  rw [same]
  exact h

theorem reflects (g : Nat) : SourceAdmissionReflected (fixed g) goal (tag g) := by
  intro p h
  change infer (Ctx.empty (g+2)) p.2 = _
  rw [← same]
  exact h

theorem inference (g : Nat) : SourceInferenceCommutes (fixed g) goal (tag g) := by
  intro p
  change (infer (Ctx.empty (g+2)) p.2).map id = infer (Ctx.empty (trim g p.2)) p.2
  rw [same, Option.map_id]
  rfl

theorem restricts (g : Nat) : FragmentPreservingCompilation (fixed g) reader (tag g)
    (fun p result => ∃ b, result = some b ∧ b.grade ≤ max 1 g ∧
      b.grade ≤ ceiling (Support.level p.2)) := by
  refine Transport.fragment_of_checked (T := goal) (valid := Valid)
    compiler (fun _ => some) (fun _ _ h => h) (preserves g) _ ?_
  intro p b _ v
  have h : b.grade ≤ ceiling (trim g p.2) := v.1
  refine ⟨b,rfl,?_⟩
  unfold ceiling trim at h
  unfold ceiling
  omega

theorem checkExact : Capability.Derivation.SourceAdmissionExact goal
    (fun p => (compile p).isSome) := domain

theorem entry : CompilationSpec goal reader := by
  constructor
  intro s h
  obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp ((domain s).mpr h)
  have v := sound s b e
  refine ⟨⟨b,e,v⟩,rfl,?_⟩
  change safe ((compile s).map root)
  rw [e]
  exact ⟨v.2.1,trivial⟩

theorem starts : InitialInvariant goal reader := by
  intro p hp
  obtain ⟨⟨b,e,_⟩,_,h⟩ := entry.total p hp
  exact ⟨⟨root b, congrArg (Option.map root) e, e⟩,h⟩

theorem keeps {x y : Option Frame} {l : Label sig} {p : Source}
    (e : Move x l y) (h : invariant p x) : invariant p y := by
  cases e with
  | silent b j x op k a _ | reply b j x op k a _ =>
    obtain ⟨⟨u,hu,eq⟩,hc,hw⟩ := h
    cases Option.some.inj hu
    refine ⟨⟨_,rfl,eq⟩,?_,watchingStep _ _ _ _ _ hw⟩
    cases hc with
    | next all => exact all a

theorem certificate : CertificateSpec goal reader where
  initial p hp := ⟨starts p hp,(starts p hp).2⟩
  preserved _ _ _ _ h e :=
    let k := keeps ((agrees _ _ _).mp e) h
    ⟨k,k.2⟩

theorem correspondence : CorrespondenceSpec goal reader where
  actual _ _ h := h.1
  forward _ _ _ _ _ e := (agrees _ _ _).mp e
  complete _ _ _ _ h e :=
    let k := keeps e h
    ⟨_,(agrees _ _ _).mpr e,k,k.2,rfl⟩
  noFakeReply := by
    intro p s port n y h e
    change Move s (.answer port n) y at e
    cases e with
    | reply _ _ _ _ _ _ v =>
      exact ⟨⟨v,rfl⟩,⟨h.1,v,rfl⟩,⟨v,rfl⟩,Nat.lt_irrefl _,Nat.lt_succ_self _⟩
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
    | some ⟨b,j,.run z (op::k)⟩ =>
      obtain ⟨v,rfl⟩ := h
      exact ⟨_,Move.reply b _ z op k n v⟩
    | none | some ⟨_,_,.blocked⟩ | some ⟨_,_,.run _ []⟩ => contradiction

theorem progress : RuntimeProgress goal reader := by
  intro p s h
  obtain ⟨linksTo,safeAt⟩ := h
  match s with
  | none => contradiction
  | some ⟨_,_,.blocked⟩ => cases safeAt.1
  | some ⟨_,_,.run _ []⟩ => exact .inr (.inr ⟨p,linksTo,safeAt.2⟩)
  | some ⟨b,j,.run x (op::k)⟩ =>
    cases v : Raw.visible op
    · exact .inl ⟨(),_,Move.silent b j x op k 0 v⟩
    · exact .inr (.inl ⟨j,v,rfl⟩)

theorem compiledTyping : CompiledTyping goal reader := typed_ofCompilationSpec entry
theorem compiledEntry : CompiledEntry goal reader := entry_ofCompilationSpec entry
theorem initialValid : InitialValidity goal reader := initialValidity_ofCertificate certificate
theorem keepsInvariant : InvariantPreservation reader := invariant_ofCertificate certificate
theorem keepsValid : ValidityPreservation reader := validity_ofCertificate certificate
theorem belongs : RuntimeCorrespondence goal reader := runtime_ofCorrespondence correspondence
theorem forward : StepSimulationForward goal reader := forward_ofCorrespondence correspondence
theorem complete : StepSimulationComplete goal reader := complete_ofCorrespondence correspondence
theorem nextPort : ReplyAtWaitingPort goal reader := waiting_ofCorrespondence correspondence
theorem owns : ReplyOwnership goal reader := ownership_ofCorrespondence correspondence
theorem legal : ReplyLegality goal reader := replyLegal_ofCorrespondence correspondence
theorem fresh : ReplyFreshness goal reader := replyFresh_ofCorrespondence correspondence
theorem consumes : ReplyConsumption goal reader := replyConsumed_ofCorrespondence correspondence
theorem monotone : ConsumptionMonotone goal reader := keepsConsumed_ofCorrespondence correspondence
theorem allAnswers : EveryLegalReply goal reader := allReplies_ofCorrespondence correspondence


def event : Label sig → Aperture.Event
  | .quiet _ => .silent
  | .answer _ n => .reply n

/-- Every original step is retained, even a quiet step using an arbitrary
private digit. The answer stream is unchanged by the index annotation. -/
theorem replay (b : Image) {s t es}
    (h : Aperture.Graded.Trace (Raw.rules b.body) Raw.sourceLabel s es t) (i : Nat) :
    ∃ j ls, Operational.Trace goal (some ⟨b,i,s⟩) ls (some ⟨b,j,t⟩) ∧ ls.map event = es := by
  induction h generalizing i with
  | nil => exact ⟨i,[],.nil _,rfl⟩
  | @cons x k op a es t _ ih =>
    cases v : Raw.visible op
    · obtain ⟨j,ls,tr,e⟩ := ih i
      exact ⟨j,.quiet ()::ls,.cons (Move.silent b i x op k a v) tr,
        by simp [event,Raw.sourceLabel,v,e]⟩
    · obtain ⟨j,ls,tr,e⟩ := ih (i+1)
      exact ⟨j,.answer i a::ls,.cons (Move.reply b i x op k a v) tr,
        by simp [event,Raw.sourceLabel,v,e]⟩

theorem replayDelivery {g d : Nat} {b : Raw.Body g d} {x es}
    (h : Aperture.Graded.Trace (Raw.rules b) Raw.sourceLabel start es (.run x []))
    (del : Delivered d x) :
    ∃ ls z, Operational.Trace goal (some (root ⟨g,d,b⟩)) ls z ∧ done z ∧ ls.map event = es := by
  obtain ⟨j,ls,run,eq⟩ := replay ⟨g,d,b⟩ h 0
  exact ⟨ls,_,run,del,eq⟩

/-- The protocol really receives replies. Every input stream yields a
delivery trace with exactly the prefix through its first failed comparison. -/
theorem receives {n : Nat} (i : Input n) (g : Aperture.Descent.Stream) :
    ∃ m ls z, Aperture.Failure.Bad (Aperture.Bridge.test i.code) g m ∧
      Operational.Trace goal (reader.init (n,i.code,i.proof)) ls z ∧ done z ∧
      (ls.map event).flatMap Aperture.Event.answers = prefixOf (m+2) g := by
  obtain ⟨m,x,es,_,bad,_,tr,del,_,_,_,_,e,_⟩ := delivered i g
  obtain ⟨ls,z,run,dz,eq⟩ := replayDelivery tr del
  have ok : compile (n,i.code,i.proof) = some (emit i) := by
    change (read? n i.code i.proof).map emit = _
    rw [read?,dite_eq_left i.checked]
    rfl
  refine ⟨m,ls,z,bad,?_,dz,by rw [eq]; exact e⟩
  change Operational.Trace goal ((compile (n,i.code,i.proof)).map root) ls z
  rw [ok]
  exact run
end StockReader
