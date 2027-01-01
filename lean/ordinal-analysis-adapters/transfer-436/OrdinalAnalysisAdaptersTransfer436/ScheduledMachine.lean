import OrdinalAnalysisAdaptersTransfer436.MeasureCompiler

/-!
# Restricted Hilbert measures on the scheduled register machine

Search terms · RCA₀ | WKL₀ | unary measure | independent prompt semantics |
countdown erasure | reply freshness | retained proof of origin

The machine stores the residual scheduled tree, a delay and the count of
fresh prompts. The proof of reachability additionally carries the free-script
annotation and the previous digit, both erased from the runtime state.
Compilation is restricted to literal descent certificates with the syntactic
unary-measure form of DescentSource. No proof editing is claimed.
-/
set_option autoImplicit false

namespace Ground.Scheduled.Runtime

open OrdinalAnalysis OrdinalAnalysis.Operational OrdinalAnalysis.Capability.Reduction
open Aperture.Bridge Ground.Cache
open Ground.Source (Input Program)

structure Frame where
  pg : Program
  used : Nat
  tree : Run
  delay : Nat

abbrev sig : Signature where
  Source := Input
  Judgment := L2Logic.L2.Form
  Program := Option Program
  View := Option Frame
  State := Option Frame
  Arm := Unit
  Port := Nat
  Reply := Nat

def root (c : Program) : Frame := ⟨c,0,(launch c.1 c.2).tree,0⟩

/-- The labeled operational rules. The private arm is deterministic. -/
inductive Move : Option Frame → Label sig → Option Frame → Prop where
  | tick (c i t d) : Move (some ⟨c,i,t,d+1⟩) (.quiet ()) (some ⟨c,i,t,d⟩)
  | paid (c i n t) :
      Move (some ⟨c,i,.paid n t,0⟩) (.quiet ()) (some ⟨c,i,t,n+1⟩)
  | fresh (c i k n) :
      Move (some ⟨c,i,.fresh i k,0⟩) (.answer i n) (some ⟨c,i+1,k n,n+1⟩)

def update : Option Frame → Label sig → Option (Option Frame)
  | some ⟨c,i,t,d+1⟩, .quiet _ => some (some ⟨c,i,t,d⟩)
  | some ⟨c,i,.paid n t,0⟩, .quiet _ => some (some ⟨c,i,t,n+1⟩)
  | some ⟨c,i,.fresh j k,0⟩, .answer a n =>
      if a = i ∧ j = i then some (some ⟨c,i+1,k n,n+1⟩) else none
  | _, _ => none

theorem updates {x l y} : update x l = some y ↔ Move x l y := by
  constructor
  · intro e
    cases x with
    | none => cases l <;> cases e
    | some x =>
      obtain ⟨c,i,t,d⟩ := x
      cases d with
      | succ d =>
        cases l with
        | quiet a => cases a; cases e; exact .tick ..
        | answer => cases e
      | zero =>
        cases l with
        | quiet a => cases a; cases t <;> cases e; exact .paid ..
        | answer j n =>
          cases t with
          | ret | fail | paid => cases e
          | fresh k g =>
            rw [update] at e
            split at e
            · next h =>
              obtain ⟨rfl,rfl⟩ := h
              cases e
              exact .fresh ..
            · contradiction
  · intro e
    cases e with
    | tick | paid => rfl
    | fresh => simp [update]


def erase (c : Program) (i : Nat) (x : Ground.Scheduled.Machine) : Option Frame :=
  some ⟨c,i,x.1.1.tree,x.2⟩

def atProgram (c : Program) (s : Option Frame) : Prop :=
  ∃ i x, Reads c.1 c.2 x i ∧ s = erase c i x

theorem startsAt (c : Program) : atProgram c (some (root c)) :=
  ⟨0,_,.start 0,rfl⟩

abbrev P := Board.schedule (Nat × Store)

/-- Every labeled rule lifts to one countdown step at the same residual
script. In particular there is no additional choice of a shorter suffix. -/
theorem liftStep {c i x l y} (h : Move (erase c i x) l y) :
    ∃ z, P.Step z x ∧ y = erase c (i + consumes x) z := by
  rcases x with ⟨⟨s,r⟩,d⟩
  change Move (some ⟨c,i,s.tree,d⟩) l y at h
  generalize ht : s.tree = t at h
  cases h with
  | tick =>
    exact ⟨_,.tick _ _,by simp [erase,consumes,ht]⟩
  | paid _ _ n t =>
    obtain ⟨q,eq,m⟩ := Board.realize (s := s) (f := fun _ => 0) (t := t) (n := n)
      (by rw [ht]; rfl)
    exact ⟨_,P.prompt r m,by simp [erase,consumes,ht,eq]⟩
  | fresh _ _ k n =>
    obtain ⟨q,eq,m⟩ := Board.realize (s := s) (f := fun _ => n) (t := k n) (n := n)
      (by rw [ht]; rfl)
    exact ⟨_,P.prompt r m,by simp [erase,consumes,ht,eq]⟩

theorem keeps {c x l y} (h : atProgram c x) (e : Move x l y) : atProgram c y := by
  obtain ⟨i,x,hx,rfl⟩ := h
  obtain ⟨z,edge,rfl⟩ := liftStep e
  exact ⟨_,z,hx.step edge,rfl⟩

def waiting (x : Option Frame) (i : Nat) :=
  ∃ c k, x = some ⟨c,i,.fresh i k,0⟩

def consumed (x : Option Frame) (i : Nat) :=
  match x with | none => False | some f => i < f.used

def links (pg : Option Program) (x : Option Frame) :=
  ∃ c, pg = some c ∧ atProgram c x

abbrev build (wkl : Bool) := Source.compile wkl Source.Measure.pass

def infer (wkl : Bool) (p : Input) :=
  if Source.check wkl p then some (Source.sentence p.1) else none

theorem witness (wkl : Bool) :
    ∃ p q, Source.Measure.admitted wkl p ∧ infer wkl p = some q := by
  obtain ⟨c,h⟩ := Ground.Tuple.identityReader
  exact ⟨(Ground.Tuple.identityTest,c),_,⟨(Source.exact _ _).mp (h wkl).1,
    .proj 0,rfl⟩,ite_eq_left (h wkl).1⟩


/-- The observable output is the actual failed edge and the exact prefix.
The caller's certificate identifies which launched computation finished. -/
def finished (wkl : Bool) (x : Option Frame) (p : Input) :=
  ∃ c i a, build wkl p = some c ∧ x = some ⟨c,i,.fail a,0⟩ ∧ i = a.index+2 ∧
    ∃ f, a.store = stash f i ∧ First (test c.1) f a.index

def target (wkl : Bool) : Target sig where
  source := Source.Measure.admitted wkl
  contradiction p := Source.Measure.admitted wkl p ∧ Source.sentence p.1 = .eq .zero (.succ .zero)
  infer := infer wkl
  ordinaryWitness := witness wkl
  typed p pg := ∃ c, pg = some c ∧ MeasureCompiler.model p c ∧ Source.valid wkl p c
  enters pg x := x = pg.map root ∧ links pg x
  step := Move
  waiting := waiting
  owns pg x i := links pg x ∧ waiting x i
  legalReply x i _ := waiting x i
  finished := finished wkl
  belongs := links
  consumed := consumed
  edit _ _ _ := False
  owed _ _ _ := False
  normal _ _ := False
  observeEdit _ _ _ _ _ _ _ := False

def certified (wkl : Bool) (x : Option Frame) :=
  ∃ p c, Source.valid wkl p c ∧ MeasureCompiler.model p c ∧ atProgram c x

def machine (wkl : Bool) : Operational.Machine sig where
  compile := build wkl
  init p := (build wkl p).map root
  view := id
  update := update
  valid := certified wkl
  invariant p x := links (build wkl p) x

variable (wkl : Bool)

theorem entry : CompilationSpec (target wkl) (machine wkl) where
  total p hp := by
    obtain ⟨c,e⟩ := Option.isSome_iff_exists.mp ((MeasureCompiler.domain wkl p).mpr hp)
    exact ⟨⟨c,e,MeasureCompiler.emitted e,Source.Measure.correct wkl p c e⟩,
      rfl,c,e,by change atProgram c ((Source.compile wkl Source.Measure.pass p).map root)
                 rw [e]
                 exact startsAt _⟩

theorem certify {p x} (h : links (build wkl p) x) : certified wkl x := by
  obtain ⟨c,e,hc⟩ := h
  exact ⟨p,c,Source.Measure.correct wkl p c e,MeasureCompiler.emitted e,hc⟩

theorem preserved {p x l y} (h : links (build wkl p) x) (e : Move x l y) :
    links (build wkl p) y := by
  obtain ⟨c,hc,r⟩ := h
  exact ⟨c,hc,keeps r e⟩

theorem certificate : CertificateSpec (target wkl) (machine wkl) where
  initial p h :=
    let link := ((entry wkl).total p h).2.2
    ⟨link,certify wkl link⟩
  preserved _ _ _ _ h e :=
    let link := preserved wkl h (updates.mp e)
    ⟨link,certify wkl link⟩

theorem correspondence : CorrespondenceSpec (target wkl) (machine wkl) where
  actual _ _ h := h
  forward _ _ _ _ _ e := updates.mp e
  complete _ _ _ _ h e :=
    let link := preserved wkl h e
    ⟨_,updates.mpr e,link,certify wkl link,rfl⟩
  noFakeReply := by
    intro p x i n y h e
    change Move x (.answer i n) y at e
    cases e with
    | fresh c i k n =>
      have a : waiting (some ⟨c,i,.fresh i k,0⟩) i := ⟨_,_,rfl⟩
      exact ⟨a,⟨h,a⟩,a,Nat.lt_irrefl _,Nat.lt_succ_self _⟩
  keepsConsumed := by
    intro p x l y j _ e hj
    change Move x l y at e
    cases e with
    | tick | paid => exact hj
    | fresh => exact Nat.lt_succ_of_lt hj
  allReplies := by
    intro p x i n _ h _
    change waiting x i at h
    obtain ⟨c,k,rfl⟩ := h
    exact ⟨_,Move.fresh c i k n⟩


/-- Conversely every transition of the countdown semantics from a
reachable state has an executable label after erasure. -/
theorem eraseStep {c : Program} {i x y}
    (h : Reads c.1 c.2 x i) (e : P.Step y x) :
    ∃ l, Move (erase c i x) l (erase c (i + consumes x) y) := by
  rcases x with ⟨⟨s,r⟩,d⟩
  cases d with
  | succ d =>
    have eq := (P.forced _ _ _).mp e
    subst y
    exact ⟨_,.tick ..⟩
  | zero =>
    rcases y with ⟨⟨t,n⟩,k⟩
    obtain ⟨m,hk⟩ := (P.prompt_iff _ _).mp e
    change k = n+1 at hk
    subst k
    change Board.move n t s at m
    obtain ⟨f,he⟩ := m.1
    have tr : s.tree.tracks port i := h.tracks
    cases ht : s.tree <;> rw [ht] at he tr
    · cases he
    · cases he
    · rw [Tree.step] at he
      obtain ⟨hn,hu⟩ := Prod.mk.inj (Option.some.inj he)
      simp only [erase,consumes,ht,← hn,← hu]
      exact ⟨_,.paid ..⟩
    · rw [Tree.step] at he
      obtain ⟨hn,hu⟩ := Prod.mk.inj (Option.some.inj he)
      simp only [erase,consumes,ht,← hn,← hu,tr.1]
      exact ⟨_,.fresh ..⟩

theorem nextPortAux {x y a n} (h : Move x (.answer a n) y) : waiting x a := by
  cases h
  exact ⟨_,_,rfl⟩

theorem progress : RuntimeProgress (target wkl) (machine wkl) := by
  intro p s h
  change links (build wkl p) s at h
  obtain ⟨c,e,i,x,r,rfl⟩ := h
  by_cases moving : ∃ y, P.Step y x
  · obtain ⟨y,edge⟩ := moving
    obtain ⟨l,step⟩ := eraseStep (c := c) r edge
    cases l with
    | quiet => exact Or.inl ⟨_,_,step⟩
    | answer a n => exact Or.inr (Or.inl ⟨a,nextPortAux step⟩)
  · obtain ⟨_,_,total⟩ := Source.Measure.correct wkl p c e
    obtain ⟨f,m,first,out,reads⟩ := r.allTerminal total moving
    have z : x.2 = 0 := ((P.terminal_iff _).mp moving).2
    exact Or.inr (Or.inr ⟨p, c, i, ⟨m,stash f (m+2)⟩, e,
      by simp only [machine,erase,out,z,id_eq],reads,f,
      by simp only [reads],first⟩)


abbrev MeasureInput := PR 1 × L2Logic.ACA0.Certificate

def request (p : MeasureInput) : Input := (Small.below p.1,p.2)

def fixed : TransportSource sig where
  Proof := MeasureInput
  Judgment := L2Logic.L2.Form
  admitted p := Source.accepted wkl (request p)
  contradiction p := (target wkl).contradiction (request p)
  infer p := infer wkl (request p)
  normal _ _ := False
  ordinaryWitness := by
    obtain ⟨c,h⟩ := Ground.Tuple.identityReader
    refine ⟨(.proj 0,c), Source.sentence Ground.Tuple.identityTest,
      (Source.exact _ _).mp (h wkl).1,?_⟩
    exact ite_eq_left (h wkl).1

def tag : SourceTranslation (fixed wkl) := ⟨request,id⟩

/-- The actual emitted term is the closed bounded-register program
obtained from the small induction on this precise unary measure. -/
def fragment (p : MeasureInput) (pg : Option Program) :=
  pg = some (Source.emit (Small.below p.1) (Small.descent p.1))

theorem restricts :
    FragmentPreservingCompilation (fixed wkl) (machine wkl) (tag wkl) fragment :=
  fun _ h => MeasureCompiler.builds h rfl

theorem compiledTyping : CompiledTyping (target wkl) (machine wkl) :=
  typed_ofCompilationSpec (entry wkl)
theorem compiledEntry : CompiledEntry (target wkl) (machine wkl) :=
  entry_ofCompilationSpec (entry wkl)
theorem starts : InitialInvariant (target wkl) (machine wkl) :=
  initialInvariant_ofCertificate (certificate wkl)
theorem initialValid : InitialValidity (target wkl) (machine wkl) :=
  initialValidity_ofCertificate (certificate wkl)
theorem keepsInvariant : InvariantPreservation (machine wkl) :=
  invariant_ofCertificate (certificate wkl)
theorem keepsValid : ValidityPreservation (machine wkl) :=
  validity_ofCertificate (certificate wkl)
theorem belongs : RuntimeCorrespondence (target wkl) (machine wkl) :=
  runtime_ofCorrespondence (correspondence wkl)
theorem forward : StepSimulationForward (target wkl) (machine wkl) :=
  forward_ofCorrespondence (correspondence wkl)
theorem complete : StepSimulationComplete (target wkl) (machine wkl) :=
  complete_ofCorrespondence (correspondence wkl)
theorem nextPort : ReplyAtWaitingPort (target wkl) (machine wkl) :=
  waiting_ofCorrespondence (correspondence wkl)
theorem owns : ReplyOwnership (target wkl) (machine wkl) :=
  ownership_ofCorrespondence (correspondence wkl)
theorem legal : ReplyLegality (target wkl) (machine wkl) :=
  replyLegal_ofCorrespondence (correspondence wkl)
theorem fresh : ReplyFreshness (target wkl) (machine wkl) :=
  replyFresh_ofCorrespondence (correspondence wkl)
theorem consumes : ReplyConsumption (target wkl) (machine wkl) :=
  replyConsumed_ofCorrespondence (correspondence wkl)
theorem monotone : ConsumptionMonotone (target wkl) (machine wkl) :=
  keepsConsumed_ofCorrespondence (correspondence wkl)
theorem allAnswers : EveryLegalReply (target wkl) (machine wkl) :=
  allReplies_ofCorrespondence (correspondence wkl)


/-! ## Ordinal quotation after erasing the script annotation

The prompt height is intrinsic to the scheduled tree. A payment has one
child while a read has all natural replies. The countdown label below is
an upper bound and is not asserted to be the exact countdown rank.
-/

open Ordinal
noncomputable section

def height : Run → Ordinal.{0}
  | .ret _ | .fail _ => 0
  | .paid _ t => Order.succ (height t)
  | .fresh _ k => ⨆ n, Order.succ (height (k n))

theorem response_lt (i : Nat) (k : Nat → Run) (n : Nat) :
    height (k n) < height (.fresh i k) :=
  Order.succ_le_iff.mp (Ordinal.le_iSup (fun j => Order.succ (height (k j))) n)

theorem heightDrops {t s : Board (Nat × Store)} (e : P.asks t s) :
    height t.tree < height s.tree := by
  obtain ⟨n,⟨f,h⟩,_⟩ := e
  cases eq : s.tree <;> rw [eq] at h
  · cases h
  · cases h
  · rw [Tree.step] at h
    rw [←(Prod.mk.inj (Option.some.inj h)).2, height]
    exact Order.lt_succ _
  · rw [Tree.step] at h
    rw [←(Prod.mk.inj (Option.some.inj h)).2]
    exact response_lt ..

theorem actualHeight (s : Board (Nat × Store)) : height s.tree = P.promptRank s := by
  induction s using P.wfAsks.induction with
  | h s ih =>
    apply le_antisymm
    · have child : ∀ (n : Nat) (u : Run) (f : Stream), s.tree.step f = some (n,u) →
          Order.succ (height u) ≤ P.promptRank s := by
        intro n u f e
        obtain ⟨t,et,m⟩ := Board.realize e
        have a : P.asks t s := ⟨n,m⟩
        rw [←et, ih t a]
        exact Order.succ_le_iff.mpr (WellFounded.rank_lt_of_rel a)
      cases eq : s.tree with
      | ret | fail => exact zero_le
      | paid n t => exact child n t (fun _ => 0) (by rw [eq]; rfl)
      | fresh i k =>
        rw [height]
        exact Ordinal.iSup_le fun n => child n (k n) (fun _ => n) (by rw [eq]; rfl)
    · rw [Countdown.Schedule.promptRank, WellFounded.rank_eq]
      apply Ordinal.iSup_le
      intro t
      apply Order.succ_le_iff.mpr
      change P.promptRank t.1 < _
      rw [← ih t.1 t.2]
      exact heightDrops t.2


def potential : Option Frame → Ordinal.{0}
  | none => 0
  | some s => ω * height s.tree + s.delay

theorem bound (x : Option Frame) (h : certified wkl x) : potential x < ω ^ ω := by
  change certified wkl x at h
  obtain ⟨_,c,_,_,i,s,_,rfl⟩ := h
  change ω * height s.1.1.tree + (s.2 : Ordinal) < ω ^ ω
  rw [actualHeight]
  exact lt_of_le_of_lt (add_le_add_left (mul_le_mul_right (P.promptBound s.1.1) _) _)
    (P.bounded s)

private theorem finiteGap {a b : Ordinal.{0}} (h : a < b) (k : Nat) :
    ω * a + (k : Ordinal) < ω * b := by
  apply lt_of_lt_of_le _ (mul_le_mul_right (Order.succ_le_iff.mpr h) _)
  rw [Order.succ_eq_add_one,mul_add_one]
  exact add_lt_add_right (natCast_lt_omega0 _) _

theorem drops {x l y} (h : Move x l y) : potential y < potential x := by
  cases h with
  | tick _ _ _ d =>
    exact add_lt_add_right (Nat.cast_lt.mpr (Nat.lt_succ_self d)) _
  | paid =>
    apply lt_of_lt_of_le _ le_self_add
    exact finiteGap (Order.lt_succ _) _
  | fresh =>
    apply lt_of_lt_of_le _ le_self_add
    exact finiteGap (response_lt ..) _


/-- A small interval type. The top is reserved for out-of-range values.
Only the actual image of certified states is asserted to avoid it. -/
abbrev Value := (Order.succ (ω ^ ω : Ordinal.{0})).ToType

def readValue (a : Value) : Ordinal.{0} := (Ordinal.ToType.mk.symm a).val

def ord : OrdinalAnalysis.Order Value where
  legal a := readValue a < ω ^ ω
  before x y := readValue x < readValue y

def code (a : Ordinal.{0}) : Value :=
  Ordinal.ToType.mk ⟨min a (ω ^ ω),by
    exact lt_of_le_of_lt (min_le_right a (ω ^ ω)) (Order.lt_succ _)⟩

def zero := code 0

def rate (x : Option Frame) : Value := code (potential x)

theorem readCode {a : Ordinal.{0}} (ha : a < ω ^ ω) : readValue (code a) = a := by
  simp [readValue, code, min_eq_left ha.le]

theorem legalQuote : QuoteLegality (machine wkl) ord rate := by
  intro x h
  have hx := bound wkl x h
  change readValue (code (potential x)) < ω ^ ω
  rw [readCode hx]
  exact hx

theorem strict : StrictMachineDescent (machine wkl) ord rate := by
  intro p x l y h e
  have hx := bound wkl x (certify wkl h)
  have hy := drops (updates.mp e)
  change readValue (code (potential y)) < readValue (code (potential x))
  rw [readCode hx, readCode (hy.trans hx)]
  exact hy

def ranking : RankSpec (machine wkl) ord :=
  ⟨rate,legalQuote wkl,strict wkl⟩

theorem terminalZero :
    Capability.Reduction.TerminalZero (target wkl) (machine wkl) (ranking wkl) zero where
  legalZero := by
    have lt : (0 : Ordinal.{0}) < ω ^ ω := opow_pos _ omega0_pos
    change readValue (code 0) < ω ^ ω
    rwa [readCode lt]
  least a _ := by
    change ¬ readValue a < readValue (code 0)
    rw [readCode (opow_pos _ omega0_pos)]
    exact not_lt_of_ge zero_le
  terminal := by
    intro p x q _ h
    change finished wkl x q at h
    obtain ⟨c,i,a,_,rfl,_⟩ := h
    change rate _ = zero
    simp [rate,potential,height,zero]

end



/-! ## Nonempty successful runs for the actual labeled semantics -/

def supplied (f : Stream) : Label sig → Prop
  | .quiet _ => True
  | .answer i n => n = f i

def Play (f : Stream) (x y : Option Frame) : Prop :=
  ∃ ls, Trace (target wkl) x ls y ∧ ∀ l ∈ ls, supplied f l

private theorem prepend {f : Stream} {x l y z}
    (e : Move x l y) (legal : supplied f l) (h : Play wkl f y z) :
    Play wkl f x z := by
  obtain ⟨ls,path,g⟩ := h
  refine ⟨l :: ls,.cons e path,?_⟩
  intro k hk
  rcases List.mem_cons.mp hk with rfl | hm
  · exact legal
  · exact g k hm

private theorem drain {c i t f z} (d : Nat)
    (h : Play wkl f (some ⟨c,i,t,0⟩) z) : Play wkl f (some ⟨c,i,t,d⟩) z := by
  induction d with
  | zero => exact h
  | succ d ih => exact prepend wkl (.tick ..) True.intro ih

theorem through (f : Stream) (c : Program) (t : Run) (i : Nat) (a : Answer)
    (ht : t.tracks Ground.Scheduled.port i) (out : t.result f = .error a) :
    Play wkl f (some ⟨c,i,t,0⟩) (some ⟨c,a.store.next,.fail a,0⟩) := by
  induction t generalizing i with
  | ret => cases out
  | fail b =>
    cases out
    change a.store.next = i at ht
    subst i
    exact ⟨[],.nil _,by simp⟩
  | paid n t ih =>
    exact prepend wkl (.paid ..) True.intro (drain wkl (n+1) (ih i ht out))
  | fresh j k ih =>
    have hj : j = i := ht.1
    subst j
    exact prepend wkl (.fresh c i k (f i)) rfl
      (drain wkl (f i+1) (ih (f i) (i+1) (ht.2 _) out))

/-- A terminal witness for each admitted input on every stream.
The final counter and the reverse stack both cover exactly the prefix
through the failed comparison. The runtime labels honor that same stream. -/
theorem receives (p : Input) (h : Source.Measure.admitted wkl p) (f : Stream) :
    ∃ c m, build wkl p = some c ∧ First (test p.1) f m ∧
      let y : Option Frame := some ⟨c,m+2,.fail ⟨m,stash f (m+2)⟩,0⟩
      Play wkl f ((machine wkl).init p) y ∧ (target wkl).finished y p := by
  obtain ⟨c,e⟩ := Option.isSome_iff_exists.mp ((MeasureCompiler.domain wkl p).mpr h)
  obtain ⟨_,eq,total⟩ := Source.Measure.correct wkl p c e
  obtain ⟨m,run,first⟩ := total f
  refine ⟨c,m,e,eq ▸ first,?_,c,m+2,⟨m,stash f (m+2)⟩,e,rfl,rfl,f,rfl,first⟩
  have start : (machine wkl).init p = some (root c) := congrArg (Option.map root) e
  rw [start]
  exact through wkl f c _ 0 _ (launch_tracks c.1 c.2) ((launch_run ..).mpr run)



def observation (f : Stream) (x : Option Frame) :=
  x.map fun s => (s.pg, s.tree.result f)

theorem stable {f : Stream} {x y : sig.View} (path : Play wkl f x y) :
    observation f x = observation f y := by
  obtain ⟨ls,e,r⟩ := path
  induction e with
  | nil => rfl
  | @cons x y z l ls step _ ih =>
    have rt := ih (fun k h => r k (List.mem_cons_of_mem _ h))
    apply Eq.trans _ rt
    have ok := r l (List.mem_cons_self ..)
    change Move x l y at step
    cases step with
    | tick | paid => rfl
    | fresh c i k n =>
      change n = f i at ok
      subst n
      rfl

/-- The existential success theorem cannot hide a different terminal
answer for the same stream. -/
theorem everyAnswer {p : Input} {f : Stream} {c : Program} {i : Nat} {a : Answer}
    (path : Play wkl f ((machine wkl).init p) (some ⟨c,i,.fail a,0⟩)) :
    build wkl p = some c ∧ a.store = stash f (a.index+2) ∧ First (test p.1) f a.index := by
  have eq := stable wkl path
  change observation f ((build wkl p).map root) = _ at eq
  cases h : build wkl p with
  | none => rw [h] at eq; cases eq
  | some b =>
    rw [h] at eq
    change some (b,(launch b.1 b.2).tree.result f) =
      some (c,Except.error a) at eq
    obtain ⟨rfl,run⟩ := Prod.mk.inj (Option.some.inj eq)
    obtain ⟨_,same,_⟩ := Source.Measure.correct wkl p _ h
    obtain ⟨st,first⟩ := Cache.sound ((launch_run ..).mp run)
    exact ⟨rfl,st,same ▸ first⟩


end Ground.Scheduled.Runtime
