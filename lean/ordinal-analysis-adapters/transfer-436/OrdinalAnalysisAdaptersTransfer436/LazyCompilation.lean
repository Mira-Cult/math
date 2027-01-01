import OrdinalAnalysisAdaptersTransfer436.ReaderFragment
import FiniteOrderCollapsing.Lazy.GeneralProof

/-!
Search terms · GeneralProof | Stock singleton | lazy collapse | native simulation |
capture bisimulation | support trimming | fragment-preserving compilation

A closed Stock proof gives the original CPS source and its two legal bounds.
The runtime view forgets receipts and identifies captured environments by
CRel. The exact step theorem is at this quotient, including all native
rules, without claiming exact equality of untrimmed environments.
-/
set_option autoImplicit false
namespace LazyCompilation
open OrdinalAnalysis OrdinalAnalysis.Operational Capability.Reduction
open FlatBH.GeneralProof Z3Source FiniteTrace
open Aperture.Tier Aperture.Tier.Native Aperture.Tier.Native.Ask Aperture.Tier.Source
open Aperture.Pure (S Config)
open LazyMajorant (Shadow NativeStep)
open CaptureBisimulation (CRel)

abbrev Request := Nat × Pf × Fm

def admitted (p : Request) :=
  infer (Ctx.empty p.1) p.2.1 = some ⟨[],[p.2.2]⟩

def parse (p : Request) : Option (Input p.1) :=
  if h : infer (Ctx.empty p.1) p.2.1 = some ⟨[],[p.2.2]⟩ then
    some ⟨p.2.2, p.2.1, h⟩ else none

def validOutput (p : Request) (i : Input p.1) : Prop :=
  i.proof = p.2.1 ∧ i.conclusion = p.2.2 ∧
  bound? p.1 p.2.1 p.2.2 = some (bound i) ∧ FlatBH.Surface.valid (p.1-2) (bound i) = true ∧
  lazyBound? p.1 p.2.1 p.2.2 = some (lazyBound i) ∧ ordinalValid (p.1-2) (lazyBound i) = true ∧
  Nonempty (CBV (p.1-2) [] (sourceProgram i) (M (write (ty p.2.2)))) ∧
  OperatorCertificate.actualGrade (operator i) ≤ p.1-2

theorem domain : CompilerExactDomain admitted parse := by
  intro p
  unfold parse admitted
  split <;> simp_all

theorem sound : CompilerOutputSound validOutput parse := by
  intro p i h
  unfold parse at h
  split at h
  · next ok =>
    cases h
    let z : Input p.1 := ⟨p.2.2, p.2.1, ok⟩
    exact ⟨rfl,rfl,accepted z,FlatBH.GeneralProof.legal _,lazyBoundAccepted z,lazyBoundLegal _,
      ⟨sourceTyping z⟩,OperatorCertificate.reqLe (sourceTyping z)⟩
  · contradiction

def compiler : CheckedCompiler Request (fun p => Input p.1) admitted validOutput :=
  ⟨parse,domain,sound⟩

def compile (p : Request) := (parse p).map sourceProgram

/-- Every admitted request produces the exact lazy endpoint. -/
theorem boundDomain : CompilerExactDomain admitted
    (fun p => lazyBound? p.1 p.2.1 p.2.2) := by
  intro p
  dsimp only [lazyBound?,admitted]
  split <;> simp_all

theorem boundSound : CompilerOutputSound
    (fun p b => ordinalValid (p.1-2) b = true ∧ ∃ i, parse p = some i ∧ b = lazyBound i)
    (fun p => lazyBound? p.1 p.2.1 p.2.2) := by
  intro p b h
  dsimp only [lazyBound?] at h
  split at h
  · next ok =>
    cases h
    exact ⟨lazyBoundLegal _,⟨p.2.2,p.2.1,ok⟩,by rw [parse,dite_eq_left ok],rfl⟩
  · contradiction

abbrev State := Option (S × Nat × Shadow)
abbrev View := Option (S × Nat × (Config → Prop))

abbrev sig : Operational.Signature where
  Source := Request
  Judgment := Seq
  Program := Option S
  State := State
  View := View
  Port := Nat
  Reply := Nat
  Arm := Unit

def view : State → View
  | some (e,j,s) => some (e,j,CRel s.actual)
  | none => none

def draw : Config → Bool
  | .eval .draw _ _ => true
  | _ => false

theorem drawEq {a b : Config} (h : CRel a b) : draw a = draw b := by
  cases h with
  | @eval m => cases m <;> rfl
  | ret | call => rfl

def allowed (j : Nat) (a : Config) : Label sig → Bool
  | .quiet _ => !draw a
  | .answer i _ => draw a && i == j

def digit : Label sig → Nat
  | .quiet _ => 0
  | .answer _ n => n

def advance (j : Nat) : Label sig → Nat
  | .quiet _ => j
  | .answer _ _ => j+1

def update : State → Label sig → Option State
  | some (e,j,s), l =>
    if allowed j s.actual l then
      (LazyMajorant.sourceStep (digit l) s).map (fun t => some (e,advance j l,t))
    else none
  | none,_ => none

def moves : View → Label sig → View → Prop
  | some (e,j,r),l,y => ∃ a b, r a ∧ allowed j a l = true ∧
      NativeStep (digit l) a b ∧ y = some (e,advance j l,CRel b)
  | none,_,_ => False

def valid : State → Prop
  | some (e,_,s) => s.good ∧ LazyMajorant.check (.root (StructuralMajorant.emit e))
      (LazyMajorant.marker s).1 (LazyMajorant.marker s).2 = true
  | none => False

def inv (p : Request) : State → Prop
  | some (e,_,s) => compile p = some e ∧ LazyMajorant.Trace e s
  | none => False

def root (e : S) := (e,0,Shadow.start e)

def machine : Machine sig where
  compile := compile
  init p := (compile p).map root
  view := view
  update := update
  valid := valid
  invariant := inv

def linked (program : Option S) : View → Prop
  | some (e,_,r) => program = some e ∧ ∃ a, LazyMajorant.NativeTrace e a ∧ r a
  | none => False

def waiting : View → Nat → Prop
  | some (_,j,r),i => i = j ∧ ∃ a, r a ∧ draw a = true
  | none,_ => False

def done : View → Prop
  | some (_,_,r) => ∃ v, r (.ret v .done)
  | none => False

def typed (p : Request) (b : Option S) :=
  ∃ i, parse p = some i ∧ validOutput p i ∧ b = some (sourceProgram i)

def target : Operational.Target sig where
  source := admitted
  contradiction p := infer (Ctx.empty p.1) p.2.1 = some ⟨[],[Fm.bot]⟩ ∧ p.2.2 = Fm.bot
  infer p := infer (Ctx.empty p.1) p.2.1
  ordinaryWitness := ⟨(2,StockReader.Example.proof,StockReader.Example.goal),_,
    StockReader.Example.checked,StockReader.Example.checked⟩
  typed := typed
  enters w s := s = view (w.map root) ∧ linked w s
  step := moves
  waiting := waiting
  owns w s i := linked w s ∧ waiting s i
  legalReply s i _ := waiting s i
  finished s q := linked (compile q) s ∧ done s
  belongs := linked
  consumed v i := ∃ e j r, v = some (e,j,r) ∧ i < j
  edit _ _ _ := False
  owed _ _ _ := False
  normal p q := compile p = compile q
  observeEdit _ _ _ _ _ _ _ := False

theorem closed {p : Request} {e : S} (h : compile p = some e) :
    StructuralMajorant.width (StructuralMajorant.emit e) = 0 := by
  obtain ⟨i,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact sourceClosed i

theorem nativeTrace {e : S} {s : Shadow} (t : LazyMajorant.Trace e s) :
    ∃ a, LazyMajorant.NativeTrace e a ∧ CRel s.actual a := by
    induction t with
    | start => exact ⟨_,.start,LazyMajorant.crelRefl _⟩
    | step n _ hs ih =>
      obtain ⟨a,ha,r⟩ := ih
      obtain ⟨b,hb,rb⟩ := LazyMajorant.shadowStepNative hs
      obtain ⟨c,hc,rc⟩ := LazyMajorant.nativeStepTransport hb r
      exact ⟨c,.step n ha hc,LazyMajorant.crelTrans (LazyMajorant.crelSymm rb) rc⟩

theorem belongs : RuntimeCorrespondence target machine := by
  intro p x h
  change inv p x at h
  change linked (compile p) (view x)
  match x with
  | none => contradiction
  | some (e,j,s) =>
    exact ⟨h.1,nativeTrace h.2⟩

theorem compiles : CompilationSpec target machine := by
  constructor
  intro p hp
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp ((domain p).mpr hp)
  have h : compile p = some (sourceProgram i) := by rw [compile,hi]; rfl
  refine ⟨⟨i,hi,sound _ _ hi,h⟩,rfl,?_⟩
  change linked (compile p) (view ((compile p).map root))
  rw [h]
  exact ⟨rfl,_,.start,LazyMajorant.crelRefl _⟩

theorem initial : InitialInvariant target machine := by
  intro p hp
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp ((domain p).mpr hp)
  change inv p ((compile p).map root)
  have h : compile p = some (sourceProgram i) := by rw [compile,hi]; rfl
  rw [h]
  exact ⟨h,.start⟩

theorem validOfInv {p : Request} {x : State} (h : inv p x) : valid x := by
  match x with
  | none => contradiction
  | some (_,_,_) => exact (LazyMajorant.traceInvariant (closed h.1) h.2).2

theorem preserved : InvariantPreservation machine := by
  intro p x l y h u
  change inv p x at h
  change update x l = some y at u
  match x with
  | none => contradiction
  | some (e,j,s) =>
    simp only [update] at u
    split at u
    · obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp u
      exact ⟨h.1,.step _ h.2 ht⟩
    · contradiction

theorem certificate : CertificateSpec target machine :=
  ⟨fun p hp => ⟨initial p hp,validOfInv (initial p hp)⟩,
   fun p x l y h u => ⟨preserved p x l y h u,validOfInv (preserved p x l y h u)⟩⟩

theorem sameView {a b : Config} (h : CRel a b) : CRel a = CRel b := by
  funext c
  exact propext ⟨LazyMajorant.crelTrans (LazyMajorant.crelSymm h),
    LazyMajorant.crelTrans h⟩

theorem forward : StepSimulationForward target machine := by
  intro p x l y h u
  change update x l = some y at u
  change moves (view x) l (view y)
  match x with
  | none => contradiction
  | some (e,j,s) =>
    simp only [update] at u
    split at u
    · next ok =>
      obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp u
      obtain ⟨b,hb,rb⟩ := LazyMajorant.shadowStepNative ht
      refine ⟨_,b,LazyMajorant.crelRefl _,ok,hb,?_⟩
      rw [sameView rb]
      rfl
    · contradiction

theorem complete : StepSimulationComplete target machine := by
  intro p x l y h u
  change inv p x at h
  change moves (view x) l y at u
  match x with
  | none => contradiction
  | some (e,j,s) =>
    obtain ⟨a,b,r,ok,hb,rfl⟩ := u
    obtain ⟨t,ht,rt⟩ := LazyMajorant.nativeStepLift
      (LazyMajorant.traceInvariant (closed h.1) h.2).1 r hb
    have allowed' : allowed j s.actual l = true := by
      cases l <;> simp only [allowed,drawEq r] <;> exact ok
    have u' : update (some (e,j,s)) l = some (some (e,advance j l,t)) := by
      simp [update,allowed',ht]
    have k := certificate.preserved p (some (e,j,s)) l (some (e,advance j l,t)) h u'
    refine ⟨_,u',k.1,k.2,?_⟩
    rw [← sameView rt]
    rfl

theorem progress : RuntimeProgress target machine := by
  intro p x h
  change inv p x at h
  match x with
  | none => contradiction
  | some (e,j,s) =>
    have safe := (LazyMajorant.traceInvariant (closed h.1) h.2).1
    rcases LazyMajorant.shadowProgress safe 0 with ⟨a,rfl⟩ | ⟨t,ht⟩
    · exact .inr (.inr ⟨p,belongs p (some (e,j,.ret a .done)) h,_,LazyMajorant.crelRefl _⟩)
    cases d : draw s.actual
    · have ok : update (some (e,j,s)) (.quiet ()) = some (some (e,j,t)) := by
        simp [update,allowed,d,digit,advance,ht]
      exact .inl ⟨(),_,forward p (some (e,j,s)) (.quiet ()) (some (e,j,t)) h ok⟩
    · exact .inr (.inl ⟨j,rfl,_,LazyMajorant.crelRefl _,d⟩)

theorem compiledTyping : CompiledTyping target machine := typed_ofCompilationSpec compiles
theorem compiledEntry : CompiledEntry target machine := entry_ofCompilationSpec compiles
theorem initialValid : InitialValidity target machine := initialValidity_ofCertificate certificate
theorem keepsValid : ValidityPreservation machine := validity_ofCertificate certificate

/-- Lower the requested ceiling to the proof's support only when this
does not enlarge the source context. This includes rejected inputs. -/
def fixed (g : Nat) : TransportSource sig where
  Proof := Pf × Fm
  Judgment := Seq
  admitted p := admitted (g+2,p)
  contradiction p := infer (Ctx.empty (g+2)) p.1 = some ⟨[],[Fm.bot]⟩ ∧ p.2 = Fm.bot
  infer p := infer (Ctx.empty (g+2)) p.1
  ordinaryWitness := ⟨(StockReader.Example.proof,StockReader.Example.goal),_,
    StockReader.Example.accepts g,StockReader.Example.accepts g⟩
  normal p q := compile (g+2,p) = compile (g+2,q)

def trim (g : Nat) : SourceTranslation (fixed g) :=
  ⟨fun p => (StockReader.trim g p.1,p),id⟩

theorem same (g : Nat) (p : Pf × Fm) :
    admitted (StockReader.trim g p.1,p) ↔ admitted (g+2,p) := by
  simp only [admitted,StockReader.same]

theorem preserves (g : Nat) : SourceAdmissionPreserved (fixed g) target (trim g) :=
  fun p => (same g p).mpr

theorem reflects (g : Nat) : SourceAdmissionReflected (fixed g) target (trim g) :=
  fun p => (same g p).mp

theorem commutes (g : Nat) : SourceInferenceCommutes (fixed g) target (trim g) := by
  intro p
  change (infer (Ctx.empty (g+2)) p.1).map id = infer (Ctx.empty (StockReader.trim g p.1)) p.1
  rw [StockReader.same,Option.map_id]
  rfl

theorem injective (g : Nat) : SourceJudgmentInjective (fixed g) (trim g) :=
  fun _ _ h => h

theorem contradictionExact (g : Nat) (p : Pf × Fm) :
    target.contradiction ((trim g).proof p) ↔ (fixed g).contradiction p := by
  simp only [target,trim,fixed,StockReader.same]

theorem contradictionPreserved (g : Nat) : SourceContradictionPreserved (fixed g) target (trim g) :=
  fun p => (contradictionExact g p).mpr

theorem contradictionAccepted : ContradictionAdmission target := by
  intro p h
  change admitted p
  unfold admitted
  rw [h.2]
  exact h.1

theorem fragment (g : Nat) : FragmentPreservingCompilation (fixed g) machine (trim g)
    (fun p result => ∃ i : Input (StockReader.trim g p.1),
      i.proof = p.1 ∧ i.conclusion = p.2 ∧ result = some (sourceProgram i) ∧
      OperatorCertificate.actualGrade (operator i) ≤ g ∧
      OperatorCertificate.actualGrade (operator i) ≤ Support.level p.1 - 2 ∧
      ordinalValid (StockReader.trim g p.1 - 2) (lazyBound i) = true) := by
  refine Transport.fragment_of_checked (T := target) (valid := validOutput)
    compiler (fun _ i => some (sourceProgram i)) ?_ (preserves g) _ ?_
  · intro p i h
    change parse p = some i at h
    change (parse p).map sourceProgram = _
    rw [h]
    rfl
  · intro p i _ hi
    obtain ⟨hp,hc,_,_,_,hl,_,hg⟩ := hi
    refine ⟨i,hp,hc,rfl,?_,?_,hl⟩
    · exact Nat.le_trans hg (show min (g+2) (Support.level p.1) - 2 ≤ g by omega)
    · exact Nat.le_trans hg (Nat.sub_le_sub_right (Nat.min_le_right _ _) 2)

/-- The endpoint selected by the compiler and the two descending lazy
markers use the same source derivation, not just the same grade. -/
theorem updateBelow {p : Request} {i : Input p.1} (hi : parse p = some i)
    {j : Nat} {s t : Shadow} {l : Label sig}
    (h : inv p (some (sourceProgram i,j,s)))
    (u : update (some (sourceProgram i,j,s)) l =
      some (some (sourceProgram i,advance j l,t))) :
    ∃ x y, lazyMark i t = some x ∧ lazyMark i s = some y ∧
      ordinalValid (p.1-2) x = true ∧ ordinalValid (p.1-2) y = true ∧
      ordinalCompare x y = .lt ∧ ordinalCompare y (lazyBound i) = .lt ∧
      lazyBound? p.1 p.2.1 p.2.2 = some (lazyBound i) := by
  simp only [update] at u
  split at u
  · obtain ⟨z,hz,e⟩ := Option.map_eq_some_iff.mp u
    cases e
    obtain ⟨x,y,hx,hy,vx,vy,d,b⟩ := literalDescent i h.2 hz
    exact ⟨x,y,hx,hy,vx,vy,d,b,(sound _ _ hi).2.2.2.2.1⟩
  · contradiction

/-- A draw consumes precisely the chronological port. These statements
are unconditional on the native view. The closed-stock CPS image need
not contain any particular draw. -/
theorem reply {x y : View} {i n : Nat} (h : moves x (.answer i n) y) :
    waiting x i ∧ ¬ target.consumed x i ∧ target.consumed y i := by
  match x with
  | none => contradiction
  | some (e,j,r) =>
    obtain ⟨a,b,ha,ok,_,rfl⟩ := h
    simp only [allowed,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨d,rfl⟩ := ok
    exact ⟨⟨rfl,a,ha,d⟩,by simp [target],_,_,_,rfl,Nat.lt_succ_self _⟩

theorem replies {x : View} {i : Nat} (n : Nat) (h : waiting x i) :
    ∃ y, moves x (.answer i n) y := by
  match x with
  | none => contradiction
  | some (e,j,r) =>
    obtain ⟨rfl,a,ha,d⟩ := h
    match a with
    | .eval .draw env k =>
      exact ⟨_,_,_,ha,by simp [allowed,draw],.draw,rfl⟩
    | .eval (.var _) _ _ | .eval (.lam _) _ _ | .eval (.app _ _) _ _
    | .ret .. | .call .. => contradiction

theorem increases {x y : View} {l : Label sig} {i : Nat}
    (h : moves x l y) (hc : target.consumed x i) : target.consumed y i := by
  obtain ⟨e,j,r,rfl,lt⟩ := hc
  obtain ⟨_,b,_,_,_,rfl⟩ := h
  refine ⟨_,_,_,rfl,?_⟩
  cases l with
  | quiet => exact lt
  | answer => exact Nat.lt_succ_of_lt lt

theorem correspondence : CorrespondenceSpec target machine where
  actual := belongs
  forward := forward
  complete := complete
  noFakeReply p x _ _ _ h u :=
    let g := reply u
    ⟨g.1,⟨belongs p x h,g.1⟩,g.1,g.2⟩
  keepsConsumed _ _ _ _ _ _ h c := increases h c
  allReplies _ _ _ n _ w _ := replies n w

theorem drawControl (n : Nat) :
    waiting (view (some (root .draw))) 0 ∧
    ∃ t, update (some (root .draw)) (.answer 0 n) = some t ∧
      moves (view (some (root .draw))) (.answer 0 n) (view t) := by
  let s := Shadow.start .draw
  let t := Shadow.ret ⟨.joined .allNumerals n 1 (.num n),1⟩ .done
  refine ⟨⟨rfl,s.actual,LazyMajorant.crelRefl _,rfl⟩,some (.draw,1,t),rfl,?_⟩
  exact ⟨s.actual,t.actual,LazyMajorant.crelRefl _,rfl,.draw,rfl⟩

namespace Component

/-- The full typed input of LazyFlat.sourceDescent, distinct from the
Stock image. Here a reachable draw exists even at grade zero. -/
structure Job where
  grade : Nat
  term : S
  result : Ty
  typing : CBV grade [] term result
  closed : StructuralMajorant.width (StructuralMajorant.emit term) = 0

def ofStock {k : Nat} (i : Input k) : Job :=
  ⟨k-2,sourceProgram i,_,sourceTyping i,sourceClosed i⟩

def ask : Job := ⟨0,.draw,_,.draw,rfl⟩

abbrev signature : Operational.Signature := { sig with Source := Job, Judgment := Ty }

def label : Label signature → Label sig
  | .quiet i => .quiet i
  | .answer j n => .answer j n

def runtime : Machine signature where
  compile p := some p.term
  init p := some (root p.term)
  view := view
  update x l := update x (label l)
  valid := valid
  invariant p x := ∃ j s, x = some (p.term,j,s) ∧ LazyMajorant.Trace p.term s

def native : Operational.Target signature where
  source p := StructuralMajorant.width (StructuralMajorant.emit p.term) = 0
  contradiction _ := False
  infer p := some p.result
  ordinaryWitness := ⟨ask,_,ask.closed,rfl⟩
  typed p b := ∃ m, b = some m ∧ Nonempty (CBV p.grade [] m p.result)
  enters := target.enters
  step x l := moves x (label l)
  waiting := waiting
  owns := target.owns
  legalReply := target.legalReply
  finished x q := linked (some q.term) x ∧ done x
  belongs := linked
  consumed := target.consumed
  edit _ _ _ := False
  owed _ _ _ := False
  normal p q := p.term = q.term
  observeEdit _ _ _ _ _ _ _ := False

theorem actualDraw (n : Nat) :
    runtime.invariant ask (runtime.init ask) ∧ native.waiting (runtime.view (runtime.init ask)) 0 ∧
    ∃ t, runtime.update (runtime.init ask) (.answer 0 n) = some t ∧
      native.step (runtime.view (runtime.init ask)) (.answer 0 n) (runtime.view t) :=
  ⟨⟨0,_,rfl,.start⟩,drawControl n⟩

/-- Every reachable update on the typed component has literal lazy
collapse markers, even for jobs outside the Stock image. -/
theorem below (p : Job) {j : Nat} {s t : Shadow} {l : Label signature}
    (h : runtime.invariant p (some (p.term,j,s)))
    (u : runtime.update (some (p.term,j,s)) l =
      some (some (p.term,advance j (label l),t))) :
    let op := OperatorCertificate.extract p.typing
    ∃ x y, LazyFlat.assign op (LazyMajorant.marker t) = some x ∧
      LazyFlat.assign op (LazyMajorant.marker s) = some y ∧
      LazyFlat.valid p.grade x = true ∧ LazyFlat.valid p.grade y = true ∧
      LazyFlat.compare x y = .lt ∧ LazyFlat.compare y (LazyFlat.bound op) = .lt := by
  obtain ⟨_,_,eq,tr⟩ := h
  cases eq
  change update (some (p.term,j,s)) (label l) = _ at u
  simp only [update] at u
  split at u
  · obtain ⟨_,ht,e⟩ := Option.map_eq_some_iff.mp u
    cases e
    exact LazyFlat.sourceDescent p.typing p.closed tr ht
  · contradiction

theorem atPort : ReplyAtWaitingPort native runtime :=
  fun _ _ _ _ _ _ u => (reply u).1

theorem owns : ReplyOwnership native runtime := by
  intro p x i n y h u
  have w := atPort p x i n y h u
  obtain ⟨j,s,rfl,t⟩ := h
  exact ⟨⟨rfl,nativeTrace t⟩,w⟩

theorem replyLegal : ReplyLegality native runtime :=
  fun _ _ _ _ _ _ u => (reply u).1

theorem fresh : ReplyFreshness native runtime :=
  fun _ _ _ _ _ _ u => (reply u).2.1

theorem consumed : ReplyConsumption native runtime :=
  fun _ _ _ _ _ _ u => (reply u).2.2

theorem monotone : ConsumptionMonotone native runtime :=
  fun _ _ _ _ _ _ u c => increases u c

theorem allAnswers : EveryLegalReply native runtime :=
  fun _ _ _ n _ h _ => replies n h

end Component
end LazyCompilation
