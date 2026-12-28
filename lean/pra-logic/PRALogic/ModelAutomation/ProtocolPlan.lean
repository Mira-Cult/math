import PRALogic.ModelAutomation
import PRALogic.ProofObservationLocal

/-! A typed high-level certificate plan is the single description from which
actual PR code, model recurrence equations, QF induction, monitor terms, and
an original object-PRA proof recipe are obtained. Only real local arithmetic
conditions remain to be proved. -/
namespace PRALogic.ModelAutomation
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Object Aperture.PRA.Object.Automation

/-- Stage-only monitors preserve the exact old PR2 term. Certificate monitors
are typed at PR3 and explicitly substitute the actual computed certificate. -/
inductive PlanMonitor where
  | stage : Expr 2 → PlanMonitor
  | certificate : Expr 3 → PlanMonitor

namespace PlanMonitor
def value {M : Type} [Ops M] (i x c : M) : PlanMonitor → M
  | .stage e => e.value (push i (push x Fin.elim0))
  | .certificate e => e.value (push i (push x (push c Fin.elim0)))
end PlanMonitor

structure ProtocolPlan where
  check : Expr 1
  initial : Expr 1
  update : Expr 3
  valid : Expr 3
  /-- A monitor may observe the actual certificate, not a substitute value.
  All arity-three expressions use stage, input, certificate in that order. -/
  monitors : List PlanMonitor

namespace ProtocolPlan
variable (p : ProtocolPlan)

def protocol : Protocol := ⟨p.check.compile, p.initial.compile, p.valid.compile, p.update.compile⟩

def recursion : Recurrence 1 :=
  ⟨p.initial, .call p.update.compile (push (.var 1) (push (.var 2) (push (.var 0) Fin.elim0)))⟩

/-- This is exactly the canonical certificate term, not only equivalent on Nat. -/
theorem certExact : p.recursion.program = p.protocol.cert := by
  change PR.recN p.initial.compile
    (.comp p.update.compile (fun j => Expr.compile (push (.var 1) (push (.var 2) (push (.var 0) Fin.elim0)) j))) =
    PR.recN p.initial.compile (.comp p.update.compile (push (.proj 1) (push (.proj 2) (push (.proj 0) Fin.elim0))))
  congr 2
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun l => Fin.cases rfl (fun v => Fin.elim0 v) l) j) i

variable {M : Type} [Ops M] [Model M]

def auth (x : M) : Prop := p.check.value (push x Fin.elim0) = O
def initValue (x : M) : M := p.initial.value (push x Fin.elim0)
def validAt (i x c : M) : Prop := p.valid.value (push i (push x (push c Fin.elim0))) = O
def updateAt (i x c : M) : M := p.update.value (push i (push x (push c Fin.elim0)))

def certificate (i x : M) : M := at2 p.protocol.cert i x

theorem authExact (x : M) : p.auth x ↔ at1 p.protocol.check x = O := by
  simp only [auth, protocol, at1, Expr.compileExact]
theorem validExact (i x c : M) : p.validAt i x c ↔ at3 p.protocol.valid i x c = O := by
  simp only [validAt, protocol, at3, Expr.compileExact]
theorem initExact (x : M) : p.initValue x = at1 p.protocol.initial x :=
  (Expr.compileExact p.initial (push x Fin.elim0)).symm
theorem updateExact (i x c : M) : p.updateAt i x c = at3 p.protocol.update i x c :=
  (Expr.compileExact p.update (push i (push x (push c Fin.elim0)))).symm

theorem certificateZero (x : M) : p.certificate Z x = p.initValue x := by
  unfold certificate initValue at2
  rw [← p.certExact]
  exact Recurrence.zero p.recursion (push x Fin.elim0)

theorem certificateSucc (i x : M) : p.certificate (S i) x = p.updateAt i x (p.certificate i x) := by
  unfold certificate
  rw [← p.certExact]
  change p.recursion.read (S i) (push x Fin.elim0) = p.updateAt i x (p.recursion.read i (push x Fin.elim0))
  rw [Recurrence.succ]
  change eval p.update.compile (fun j => Expr.value
    (push (p.recursion.read i (push x Fin.elim0)) (push i (push x Fin.elim0)))
    (push (.var 1) (push (.var 2) (push (.var 0) Fin.elim0)) j)) = _
  rw [Expr.compileExact]
  unfold updateAt
  congr 1
  funext j
  exact Fin.cases rfl (fun l => Fin.cases rfl (fun u => Fin.cases rfl (fun w => Fin.elim0 w) u) l) j

/-- Only the mathematical base and successor laws on explicit model values.
They are local, not a supplied global induction theorem. -/
structure Local (x : M) : Prop where
  start : p.auth x → p.validAt Z x (p.initValue x)
  step : ∀ i c, p.auth x → p.validAt i x c → p.validAt (S i) x (p.updateAt i x c)

theorem compileLocal {x : M} (h : p.Local x) : p.protocol.Local x where
  start q := by
    rw [← p.initExact]
    exact (p.validExact _ _ _).mp (h.start ((p.authExact _).mpr q))
  step i c q v := by
    rw [← p.updateExact]
    exact (p.validExact _ _ _).mp (h.step i c ((p.authExact _).mpr q) ((p.validExact _ _ _).mpr v))

/-- The induction matrix is generated from the one plan; the certificate is
its actual computed PR term. -/
def invariant : Matrix 2 :=
  let i : Expr 2 := Expr.inductionVar
  let x : Expr 2 := Expr.parameter 0
  .eq (Expr.tri p.protocol.valid i x (Expr.bin p.protocol.cert i x)) (Expr.numeral 1)

theorem invariantValue (i x : M) :
    p.invariant.value (push i (push x Fin.elim0)) ↔ p.validAt i x (p.certificate i x) := by
  simp only [invariant, model_clause, validAt, certificate, protocol, at3, at2, Expr.compileExact, O]

/-- Only two mathematical cases, with QF syntactic admissibility generated
from the invariant description. -/
theorem checked {x : M} (h : p.Local x) (q : p.auth x) (i : M) :
    p.validAt i x (p.certificate i x) := by
  apply (p.invariantValue i x).mp
  apply Matrix.inductionOn p.invariant (push x Fin.elim0)
  · rw [p.invariantValue, p.certificateZero]
    exact h.start q
  · intro j ih
    rw [p.invariantValue, p.certificateSucc]
    exact h.step j _ q ((p.invariantValue _ _).mp ih)

/-- Actual monitor expression under the typed environment (i,x,certificate).
`subst` is literal PR syntax compilation, not a hidden semantic call. -/
def monitorExpr (e : Expr 3) : Expr 2 :=
  e.subst (push (.var 0) (push (.var 1) (push (.raw p.protocol.cert) Fin.elim0)))

def monitorCode : PlanMonitor → PR 2
  | .stage e => e.compile
  | .certificate e => (p.monitorExpr e).compile

def monitorCodes : List (PR 2) := p.monitors.map p.monitorCode

theorem certificateMonitorExact (e : Expr 3) (i x : M) :
    at2 (p.monitorExpr e).compile i x = e.value (push i (push x (push (p.certificate i x) Fin.elim0))) := by
  unfold at2 monitorExpr certificate
  rw [Expr.compileExact, Expr.substValue]
  congr 1
  funext j
  exact Fin.cases rfl (fun l => Fin.cases rfl (fun u => Fin.cases rfl (fun w => Fin.elim0 w) u) l) j

theorem monitorExact (e : PlanMonitor) (i x : M) :
    at2 (p.monitorCode e) i x = e.value i x (p.certificate i x) := by
  cases e with
  | stage e => exact Expr.compileExact e _
  | certificate e => exact p.certificateMonitorExact e _ _

/-- Exactly one local monitor law per monitor (possibly observing certificate),
not a proof of the complete global formula. -/
def Live : Prop := ∀ (M : Type) [Ops M] [Model M], ∀ e ∈ p.monitors, ∀ i x c : M,
  p.auth x → p.validAt i x c → e.value i x c = O

theorem compileLive (h : p.Live) : ProtocolLocals.LiveAtCert p.protocol p.monitorCodes := by
  intro M _ _ a ha i x q v
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  rw [p.monitorExact]
  exact h M e he i x _ ((p.authExact _).mpr q) ((p.validExact _ _ _).mpr v)

/-- The literal original free-variable object formula and scope-aware recipe. -/
def claim : Fm := protocolObservedClaim p.protocol p.monitorCodes

def recipe : Recipe ⟨[], p.claim⟩ := protocolObservedRecipe p.protocol p.monitorCodes

/-- Exact generated object context and formula of every obligation. -/
theorem obligationRoster : p.recipe.obligations =
    [⟨[protocolInput p.protocol],(protocolMatrix p.protocol).plug .zero⟩,
     ⟨(protocolMatrix p.protocol).plug (.var (Recipe.fresh [protocolInput p.protocol] (protocolMatrix p.protocol))) ::
        [protocolInput p.protocol],
      (protocolMatrix p.protocol).plug
        (.succ (.var (Recipe.fresh [protocolInput p.protocol] (protocolMatrix p.protocol))))⟩] ++
    (p.monitorCodes.map fun a => ⟨(protocolMatrix p.protocol).plug (.var 1)::[protocolInput p.protocol], monitor a⟩) :=
  observedGoals p.protocol p.monitorCodes

theorem obligationCount : p.recipe.obligations.length = p.monitors.length + 2 := by
  rw [recipe, observedCount, monitorCodes, List.length_map]

/-- Existing object-proof recipe discharges exactly base, step, then each
monitor. The arbitrary-model local theorem uses proven completeness only for
those local sequents; the shared induction is the actual object constructor. -/
theorem derive (locals : ∀ (M : Type) [Ops M] [Model M], ∀ x : M, p.Local x)
    (live : p.Live) : Derives plain [] p.claim :=
  ProtocolLocals.fromLocalAtCert p.protocol p.monitorCodes
    (fun M _ _ x => p.compileLocal (locals M x)) (p.compileLive live)


/-- The high-level mathematical obligation roster. Each condition is about
actual model values at one local instruction, not the final object theorem. -/
def Start : Prop := ∀ (M : Type) [Ops M] [Model M], ∀ x : M,
  p.auth x → p.validAt Z x (p.initValue x)

def Step : Prop := ∀ (M : Type) [Ops M] [Model M], ∀ i x c : M,
  p.auth x → p.validAt i x c → p.validAt (S i) x (p.updateAt i x c)

def MonitorLaw (e : PlanMonitor) : Prop := ∀ (M : Type) [Ops M] [Model M], ∀ i x c : M,
  p.auth x → p.validAt i x c → e.value i x c = O

inductive SolvedMonitors (p : ProtocolPlan) : List PlanMonitor → Prop where
  | nil : SolvedMonitors p []
  | cons {e : PlanMonitor} {es : List PlanMonitor} : p.MonitorLaw e →
      SolvedMonitors p es → SolvedMonitors p (e::es)

theorem SolvedMonitors.get {p : ProtocolPlan} {es : List PlanMonitor}
    (s : SolvedMonitors p es) (e : PlanMonitor) (he : e ∈ es) : p.MonitorLaw e := by
  induction s with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp he with rfl|he
    · exact h
    · exact ih he

theorem derivePlan (base : p.Start) (step : p.Step)
    (monitors : SolvedMonitors p p.monitors) : Derives plain [] p.claim := by
  apply p.derive
  · intro M _ _ x
    exact ⟨base M x, fun i c => step M i x c⟩
  · intro M _ _ e he
    exact monitors.get e he M

/-- Generate the two local mathematical clauses and one local clause per
statically listed monitor, preserving order. The only discharged goals are
actual constructors of the finite monitor roster. -/
macro "protocol_plan " p:term : tactic =>
  `(tactic| (apply (ProtocolPlan.derivePlan $p); repeat' first
    | apply SolvedMonitors.cons | exact SolvedMonitors.nil))

/-- Lift the exact original generic protocol and PR2 observations, retaining
literal code identity. No semantic-only re-encoding of an original monitor. -/
def ofProtocol (q : Protocol) (as : List (PR 2)) : ProtocolPlan :=
  ⟨.raw q.check, .raw q.initial, .raw q.update, .raw q.valid,
    as.map fun a => .stage (.raw a)⟩

theorem ofProtocol_exact (q : Protocol) (as : List (PR 2)) :
    (ofProtocol q as).protocol = q := by cases q; rfl

theorem ofProtocol_monitors (q : Protocol) (as : List (PR 2)) :
    (ofProtocol q as).monitorCodes = as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    change a :: (ofProtocol q as).monitorCodes = a::as
    rw [ih]

theorem ofProtocol_claim (q : Protocol) (as : List (PR 2)) :
    (ofProtocol q as).claim = protocolObservedClaim q as := by
  rw [claim, ofProtocol_exact, ofProtocol_monitors]


end ProtocolPlan
end PRALogic.ModelAutomation
