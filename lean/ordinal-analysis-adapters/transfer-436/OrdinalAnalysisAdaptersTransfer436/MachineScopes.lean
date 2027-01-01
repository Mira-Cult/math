import OrdinalAnalysisAdaptersTransfer436.ScheduledMachine

/-!
# Scoped operations of the scheduled unary-measure reader

Search terms · RCA₀ | WKL₀ | checked compiler | bounded loops | prompt
reachability | countdown | waiting port | answer freshness | consumption

Each query fixes the labeled transition system and its executable
implementation, including the same compiler and admitted inputs as the
static measure adapter. The host supplies Lean operations. There is no
Gödel coding of these operations or claim of a weak-base proof.
-/
set_option autoImplicit false

namespace Ground.MachineScopes
open OrdinalAnalysis OrdinalAnalysis.Scoped OrdinalAnalysis.Operational
open OrdinalAnalysis.Capability.Reduction
open OrdinalAnalysisAdaptersRCA0WKL0436.Certificates (presentation)
open Scheduled.Runtime (sig machine target Frame update updates root)

abbrev Site := Scope (Target sig × Machine sig) (Source.Input → Prop) Unmeasured

def scope (wkl : Bool) : Site :=
  ⟨.component (presentation wkl), (target wkl, machine wkl),
    Source.Measure.admitted wkl, .unmeasured, .host, none⟩

abbrev key := MeasureCompiler.key
abbrev Law := Target sig → Machine sig → Prop
abbrev onSite (C : Law) (s : Site) := C s.presentation.1 s.presentation.2
abbrev Installed (wkl : Bool) (C : Law) :=
  At (scope wkl) (key wkl) (Fixed (scope wkl) (onSite C))

theorem selected (wkl : Bool) (C : Law) [Installed wkl C] :
    C (target wkl) (machine wkl) :=
  Scoped.read (scope wkl) (key wkl) (onSite C)

theorem sameCompiler (wkl : Bool) :
    (scope wkl).presentation.2.compile = (MeasureCompiler.scope wkl).presentation ∧
    (scope wkl).presentation.1.source = (MeasureCompiler.scope wkl).admitted :=
  ⟨rfl, rfl⟩

theorem noWiden (wkl : Bool) (C : Law) (k : Adapters.AdapterKey) :
    ¬ Nonempty (At { scope wkl with admitted := Source.accepted wkl }
      k (Fixed (scope wkl) (onSite C))) := by
  apply no_relabel
  intro e
  have h : Source.Measure.admitted wkl = Source.accepted wkl := congrArg Scope.admitted e
  exact MeasureCompiler.restricted wkl (h ▸ MeasureCompiler.domain wkl)

abbrev Preserved : Law := fun _ m => InvariantPreservation m
abbrev Valid : Law := fun _ m => ValidityPreservation m

variable (wkl : Bool)

abbrev Fragment : Law := fun _ m =>
  FragmentPreservingCompilation (Scheduled.Runtime.fixed wkl) m
    (Scheduled.Runtime.tag wkl) Scheduled.Runtime.fragment

instance fragment : Installed wkl (Fragment wkl) :=
  install _ _ _ (Scheduled.Runtime.restricts wkl)
instance typing : Installed wkl CompiledTyping :=
  install _ _ _ (Scheduled.Runtime.compiledTyping wkl)
instance entry : Installed wkl CompiledEntry :=
  install _ _ _ (Scheduled.Runtime.compiledEntry wkl)
instance initial : Installed wkl InitialInvariant :=
  install _ _ _ (Scheduled.Runtime.starts wkl)
instance valid : Installed wkl InitialValidity :=
  install _ _ _ (Scheduled.Runtime.initialValid wkl)
instance preserved : Installed wkl Preserved :=
  install _ _ _ (Scheduled.Runtime.keepsInvariant wkl)
instance validState : Installed wkl Valid :=
  install _ _ _ (Scheduled.Runtime.keepsValid wkl)
instance runtime : Installed wkl RuntimeCorrespondence :=
  install _ _ _ (Scheduled.Runtime.belongs wkl)
instance realized : Installed wkl StepSimulationForward :=
  install _ _ _ (Scheduled.Runtime.forward wkl)
instance covered : Installed wkl StepSimulationComplete :=
  install _ _ _ (Scheduled.Runtime.complete wkl)
instance advances : Installed wkl RuntimeProgress :=
  install _ _ _ (Scheduled.Runtime.progress wkl)
instance atPort : Installed wkl ReplyAtWaitingPort :=
  install _ _ _ (Scheduled.Runtime.nextPort wkl)
instance owner : Installed wkl ReplyOwnership :=
  install _ _ _ (Scheduled.Runtime.owns wkl)
instance allowed : Installed wkl ReplyLegality :=
  install _ _ _ (Scheduled.Runtime.legal wkl)
instance unused : Installed wkl ReplyFreshness :=
  install _ _ _ (Scheduled.Runtime.fresh wkl)
instance consumed : Installed wkl ReplyConsumption :=
  install _ _ _ (Scheduled.Runtime.consumes wkl)
instance retained : Installed wkl ConsumptionMonotone :=
  install _ _ _ (Scheduled.Runtime.monotone wkl)
instance replies : Installed wkl EveryLegalReply :=
  install _ _ _ (Scheduled.Runtime.allAnswers wkl)

/-! ## Reading the contracts at the concrete target and machine -/

theorem restricts :
    FragmentPreservingCompilation (Scheduled.Runtime.fixed wkl) (machine wkl)
      (Scheduled.Runtime.tag wkl) Scheduled.Runtime.fragment :=
  selected wkl (Fragment wkl)
theorem compiledTyping : CompiledTyping (target wkl) (machine wkl) :=
  selected wkl CompiledTyping
theorem compiledEntry : CompiledEntry (target wkl) (machine wkl) :=
  selected wkl CompiledEntry
theorem starts : InitialInvariant (target wkl) (machine wkl) :=
  selected wkl InitialInvariant
theorem initialValid : InitialValidity (target wkl) (machine wkl) :=
  selected wkl InitialValidity
theorem keepsInvariant : InvariantPreservation (machine wkl) :=
  selected wkl Preserved
theorem keepsValid : ValidityPreservation (machine wkl) :=
  selected wkl Valid
theorem belongs : RuntimeCorrespondence (target wkl) (machine wkl) :=
  selected wkl RuntimeCorrespondence
theorem forward : StepSimulationForward (target wkl) (machine wkl) :=
  selected wkl StepSimulationForward
theorem complete : StepSimulationComplete (target wkl) (machine wkl) :=
  selected wkl StepSimulationComplete
theorem progress : RuntimeProgress (target wkl) (machine wkl) :=
  selected wkl RuntimeProgress
theorem nextPort : ReplyAtWaitingPort (target wkl) (machine wkl) :=
  selected wkl ReplyAtWaitingPort
theorem owns : ReplyOwnership (target wkl) (machine wkl) :=
  selected wkl ReplyOwnership
theorem legal : ReplyLegality (target wkl) (machine wkl) :=
  selected wkl ReplyLegality
theorem fresh : ReplyFreshness (target wkl) (machine wkl) :=
  selected wkl ReplyFreshness
theorem consumes : ReplyConsumption (target wkl) (machine wkl) :=
  selected wkl ReplyConsumption
theorem monotone : ConsumptionMonotone (target wkl) (machine wkl) :=
  selected wkl ConsumptionMonotone
theorem allAnswers : EveryLegalReply (target wkl) (machine wkl) :=
  selected wkl EveryLegalReply

def wider : Target sig :=
  { target wkl with
    source := Source.accepted wkl
    ordinaryWitness := by
      obtain ⟨p,q,h,e⟩ := Scheduled.Runtime.witness wkl
      exact ⟨p,q,h.1,e⟩ }

/-- The implementation itself fails the wider contract, independently of
the scope check. The typed output of any accepted input would witness
success of the restricted static compiler on the full source family. -/
theorem noUniversalTyping :
    ¬ CompiledTyping (wider wkl) (machine wkl) := by
  intro allTyped
  apply MeasureCompiler.restricted wkl
  intro p
  constructor
  · exact fun h => ((MeasureCompiler.domain wkl p).mp h).1
  · intro h
    obtain ⟨c,hc,_⟩ := allTyped p h
    exact Option.isSome_iff_exists.mpr ⟨c,hc⟩

/-! ## Reaching an actual prompt -/

def Quiet (x y : Option Frame) := update x (.quiet ()) = some y

private theorem drain (c : Source.Program) (t : Scheduled.Run) (d : Nat) :
    Relation.ReflTransGen Quiet (some ⟨c,0,t,d⟩) (some ⟨c,0,t,0⟩) := by
  induction d with
  | zero => exact .refl
  | succ d ih => exact ih.head (updates.mpr (.tick ..))

private theorem toAsk (c : Source.Program) (t : Scheduled.Run)
    (ht : t.tracks Scheduled.port 0) (f : Cache.Stream) (m : Nat)
    (out : t.result f = .error ⟨m,Cache.stash f (m+2)⟩) :
    ∃ k : Nat → Scheduled.Run, Relation.ReflTransGen Quiet
      (some ⟨c,0,t,0⟩) (some ⟨c,0,.fresh 0 k,0⟩) := by
  induction t with
  | ret => cases out
  | fail a =>
    have e := Except.error.inj out
    subst a
    change m+2 = 0 at ht
    omega
  | paid n t ih =>
    obtain ⟨k,h⟩ := ih ht out
    exact ⟨k, ((drain c t (n+1)).trans h).head (updates.mpr (.paid ..))⟩
  | fresh i k =>
    have e : i = 0 := ht.1
    subst i
    exact ⟨k,.refl⟩

/-- Finite private updates lead to a fresh first prompt. Every numerical
answer causes an actual update, retains certification, and consumes the
port. Both the target and the implementation occur in this statement. -/
def FirstPrompt (p : Source.Input) :=
  ∃ x, Relation.ReflTransGen Quiet ((machine wkl).init p) x ∧
    (machine wkl).invariant p x ∧
    (target wkl).waiting ((machine wkl).view x) 0 ∧
    ¬ (target wkl).consumed ((machine wkl).view x) 0 ∧
    ∀ n, (target wkl).legalReply ((machine wkl).view x) 0 n ∧
      ∃ y, (machine wkl).update x (.answer 0 n) = some y ∧
        (machine wkl).invariant p y ∧ (machine wkl).valid y ∧
        (target wkl).consumed ((machine wkl).view y) 0

theorem reachable (p : Source.Input) (hp : (scope wkl).admitted p) :
    FirstPrompt wkl p := by
  obtain ⟨c,built⟩ := Option.isSome_iff_exists.mp ((MeasureCompiler.domain wkl p).mpr hp)
  obtain ⟨_,_,total⟩ := Source.Measure.correct wkl p c built
  obtain ⟨m,run,_⟩ := total (fun _ => 0)
  obtain ⟨k,path⟩ := toAsk c _ (Scheduled.launch_tracks c.1 c.2) _ m
    ((Scheduled.launch_run _ _ _ _).mpr run)
  have start : (machine wkl).init p = some (root c) :=
    congrArg (Option.map root) built
  let x : Option Frame := some ⟨c,0,.fresh 0 k,0⟩
  have route : Relation.ReflTransGen Quiet ((machine wkl).init p) x := by
    rw [start]
    exact path
  have along {y} (r : Relation.ReflTransGen Quiet ((machine wkl).init p) y) :
      (machine wkl).invariant p y := by
    induction r with
    | refl => exact starts wkl p hp
    | tail _ edge ih => exact keepsInvariant wkl _ _ (.quiet ()) _ ih edge
  have inv := along route
  have asking : (target wkl).waiting ((machine wkl).view x) 0 := ⟨c,k,rfl⟩
  refine ⟨x,route,inv,asking,Nat.lt_irrefl 0,?_⟩
  intro n
  obtain ⟨v,ans⟩ := allAnswers wkl p x 0 n inv asking asking
  obtain ⟨y,step,inv',ok,rfl⟩ := complete wkl p x _ _ inv ans
  exact ⟨legal wkl p x _ _ _ inv ans,y,step,inv',ok,consumes wkl p x _ _ _ inv ans⟩

theorem identityPrompt : ∃ d, ∀ b,
    (scope b).admitted (Tuple.identityTest,d) ∧ FirstPrompt b (Tuple.identityTest,d) := by
  obtain ⟨d,h⟩ := Tuple.identityReader
  refine ⟨d,fun b => ?_⟩
  obtain ⟨c,e,_⟩ := (h b).2
  have admitted := (MeasureCompiler.domain b (Tuple.identityTest,d)).mp (by rw [e]; rfl)
  exact ⟨admitted,reachable b _ admitted⟩

/-! ## Every update decreases a label

The measured family consists of certified states. The ceiling bounds the
state label strictly, without a leastness or exact-rank assertion. -/
noncomputable section
open scoped Ordinal
open Scheduled.Runtime (potential ord rate ranking readValue zero)

/-- The profile fixes the raw state label. Its definition requires no
legality, descent or termination certificate. -/
structure Ranked where
  system : Target sig
  run : Machine sig
  label : Option Frame → Scheduled.Runtime.Value

abbrev RatedSite (I : Type) := Scope Ranked Type (Measurement I Ordinal.{0})

def rates : RatedSite {x : Option Frame // (machine wkl).valid x} :=
  Scope.measured (.component (presentation wkl))
    ⟨target wkl,machine wkl,rate⟩
    ⟨(· ≤ ·),fun x => readValue (rate x.val),ω ^ ω⟩ .host none

abbrev Legal {I : Type} (s : RatedSite I) :=
  QuoteLegality s.presentation.run ord s.presentation.label

abbrev Decreases {I : Type} (s : RatedSite I) :=
  StrictMachineDescent s.presentation.run ord s.presentation.label

abbrev AtZero {I : Type} (s : RatedSite I) :=
  ∃ r : RankSpec s.presentation.run ord, r.quote = s.presentation.label ∧
    Capability.Reduction.TerminalZero s.presentation.system s.presentation.run r zero

instance quoted : At (rates wkl) (key wkl) (Fixed (rates wkl) Legal) :=
  install _ _ _ (Scheduled.Runtime.legalQuote wkl)
instance decrease : At (rates wkl) (key wkl) (Fixed (rates wkl) Decreases) :=
  install _ _ _ (Scheduled.Runtime.strict wkl)
instance terminal : At (rates wkl) (key wkl) (Fixed (rates wkl) AtZero) :=
  install _ _ _ ⟨ranking wkl,rfl,Scheduled.Runtime.terminalZero wkl⟩

theorem legalQuote : QuoteLegality (machine wkl) ord rate :=
  Scoped.read (rates wkl) (key wkl) Legal
theorem strict : StrictMachineDescent (machine wkl) ord rate :=
  Scoped.read (rates wkl) (key wkl) Decreases
theorem terminalZero :
    Capability.Reduction.TerminalZero (target wkl) (machine wkl) (ranking wkl) zero := by
  obtain ⟨⟨q,_,_⟩,same,done⟩ := Scoped.read (rates wkl) (key wkl) AtZero
  change q = rate at same
  subst q
  exact done

/-- Certified states never use the reserved value at the ceiling. -/
theorem below (x : {x : Option Frame // (machine wkl).valid x}) :
    (rates wkl).measurement.rank x < (rates wkl).measurement.ceiling :=
  legalQuote wkl x.val x.property

/-- All executable updates count, including silent countdown steps. -/
def step (m : Machine sig) (y x : Option Frame) := ∃ l, m.update x l = some y

abbrev Rooted : Law := fun t m => ∀ p, t.source p →
  Capability.Reduction.RootedAccessibility (step m) (m.init p)

theorem wf : WellFounded (step (machine wkl)) :=
  Subrelation.wf (fun ⟨_,e⟩ => Scheduled.Runtime.drops (updates.mp e))
    (InvImage.wf potential Ordinal.lt_wf)

instance roots : Installed wkl Rooted :=
  install _ _ _ (fun _ _ => ⟨(wf wkl).apply _⟩)

theorem accessible (p : Source.Input) (hp : Source.Measure.admitted wkl p) :
    Capability.Reduction.RootedAccessibility (step (machine wkl)) ((machine wkl).init p) :=
  selected wkl Rooted p hp

end
end Ground.MachineScopes

/-! ## Terminal judgment and exact rank under erasure -/

namespace Ground.Scheduled.Runtime
open OrdinalAnalysis OrdinalAnalysis.Operational OrdinalAnalysis.Capability.Reduction
open Ground.Source (Program)
variable (wkl : Bool)

/-- A waiting state cannot fake termination at zero. Reply zero is always
available there, and its successor would have a strictly smaller legal quote. -/
theorem zero_iff_finished {p x} (inv : (machine wkl).invariant p x) :
    rate x = zero ↔ ∃ q, (target wkl).finished x q := by
  constructor
  · intro h
    have no {l y} (e : Move x l y) : False := by
      have less := strict wkl _ _ _ _ inv (updates.mpr e)
      rw [h] at less
      have valid := keepsValid wkl _ _ _ _ inv (updates.mpr e)
      exact (terminalZero wkl).least _ (legalQuote wkl _ valid) less
    rcases progress wkl p x inv with ⟨a,y,hy⟩ | ⟨i,hi⟩ | done
    · exact False.elim (no hy)
    · obtain ⟨y,e⟩ := allAnswers wkl p x i 0 inv hi hi
      exact False.elim (no e)
    · exact done
  · rintro ⟨q,h⟩
    exact (terminalZero wkl).terminal p x q inv h

/-- Different Hilbert certificates can compile to the same program. The
program stores the comparison, which determines the inferred judgment. -/
theorem terminalJudgment : TerminalJudgmentPreserved (target wkl) (machine wkl) := by
  intro p x q hp hq
  obtain ⟨c,hc,i,s,_,ex⟩ := hp
  obtain ⟨d,j,a,hd,ey,_⟩ := hq
  have cd : c = d := by
    rw [ex] at ey
    exact congrArg Frame.pg (Option.some.inj ey)
  subst d
  obtain ⟨ap,ep,_⟩ := Source.Measure.correct wkl p c hc
  obtain ⟨aq,eq,_⟩ := Source.Measure.correct wkl q c hd
  change infer wkl p = infer wkl q
  rw [infer,infer,ite_eq_left ((Source.exact _ _).mpr ap),
    ite_eq_left ((Source.exact _ _).mpr aq),← ep,← eq]

open Ordinal

/-- Erasing the free-script annotation and incoming digit preserves the
actual rank of all updates, including quiet steps. This equality concerns
the countdown rank. The ordinal quote remains an upper bound. -/
theorem erasedRank {c : Program} {i x} (r : Reads c.1 c.2 x i) :
    let _ := Ground.MachineScopes.wf wkl
    WellFounded.rank (Ground.MachineScopes.step (machine wkl)) (erase c i x) = P.rank x := by
  let _ := Ground.MachineScopes.wf wkl
  induction x using P.wf.induction generalizing i with
  | h x ih =>
    apply le_antisymm
    · rw [WellFounded.rank_eq]
      apply Ordinal.iSup_le
      rintro ⟨y,l,e⟩
      obtain ⟨z,step,rfl⟩ := liftStep (updates.mp e)
      rw [ih z step (r.step step)]
      exact Order.succ_le_iff.mpr (WellFounded.rank_lt_of_rel step)
    · rw [Countdown.Schedule.rank,WellFounded.rank_eq]
      apply Ordinal.iSup_le
      rintro ⟨y,step⟩
      obtain ⟨l,e⟩ := eraseStep (c := c) r step
      change Order.succ (P.rank y) ≤ _
      rw [← ih y step (r.step step)]
      exact Order.succ_le_iff.mpr (WellFounded.rank_lt_of_rel
        (show Ground.MachineScopes.step (machine wkl) _ _ from ⟨l,updates.mpr e⟩))

end Ground.Scheduled.Runtime

namespace Ground.MachineScopes
open OrdinalAnalysis OrdinalAnalysis.Scoped OrdinalAnalysis.Capability.Reduction
open Scheduled.Runtime (target machine)

instance judgment (wkl : Bool) : Installed wkl TerminalJudgmentPreserved :=
  install _ _ _ (Scheduled.Runtime.terminalJudgment wkl)

theorem terminalJudgment (wkl : Bool) :
    TerminalJudgmentPreserved (target wkl) (machine wkl) :=
  selected wkl TerminalJudgmentPreserved

end Ground.MachineScopes
