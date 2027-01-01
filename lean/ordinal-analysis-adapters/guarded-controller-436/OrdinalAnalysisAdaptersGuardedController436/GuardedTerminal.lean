import OrdinalAnalysisAdaptersGuardedController436.QuietTerminal
import OperationalController.Physical.NormalizerBoard

/-! Real quiet guard-normalization profile: the original controller's
selected Live command, initial board, and actual output publication.
The result is an audited RichGentzen.Tree, not a purported inverse
translation to a normal Stock derivation. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.GuardedTerminal
open OrdinalAnalysis Operational
open QuietTerminal
open StockSponsor.Live.Gentzen
open RichGentzen RichGentzen.Signed Z3Source

def controller (k : Nat) : QuietController where
  Job := Input k
  Judgment := Br
  Certificate := Tree
  Board i := i.Board
  Command i := i.Command
  goal i := i.goal
  audit C t := t.audit k C
  contrary i := i.sequent = ⟨[],[]⟩
  first := Input.Board.first
  head b := b.sheet.first
  turn b z h := b.turn z h
  publish b h := (b.print h).val
  publicationAudit := by
    intro i b h
    rw [(b.print h).property]
    exact i.audited

def ordinary {k : Nat} (h : 1 < k) : Input k :=
  ⟨h,⟨Ctx.empty k,.botL⟩,by simp [Ctx.empty],⟨[.bot],[]⟩,rfl⟩

def target {k : Nat} (h : 1 < k) : Target (signature (controller k)) :=
  QuietTerminal.target (C := controller k) (ordinary h)

def machine (k : Nat) : Machine (signature (controller k)) :=
  QuietTerminal.machine

theorem actualTerminalNormalization {k : Nat} (h : 1 < k) :
    Capability.Reduction.TerminalNormalization (target h) (machine k) :=
  QuietTerminal.terminalNormalization (C := controller k) (ordinary h)

theorem actualCompilation {k : Nat} (h : 1 < k) :
    CompilationSpec (target h) (machine k) :=
  QuietTerminal.compilation (C := controller k) (ordinary h)

theorem actualCertificate {k : Nat} (h : 1 < k) :
    CertificateSpec (target h) (machine k) :=
  QuietTerminal.certificate (C := controller k) (ordinary h)

theorem actualCorrespondence {k : Nat} (h : 1 < k) :
    CorrespondenceSpec (target h) (machine k) :=
  QuietTerminal.correspondence (C := controller k) (ordinary h)

theorem actualJudgment {k : Nat} (h : 1 < k) {p : QuietTerminal.Source (controller k)}
    {x : State (controller k)} {q : QuietTerminal.Source (controller k)}
    (a : (machine k).invariant p x) (e : (target h).finished x q) :
    (target h).infer p = (target h).infer q :=
  QuietTerminal.terminalJudgment (C := controller k) (ordinary h) a e

/-- The generic transition is exactly the original board move. -/
theorem actualTurn {k : Nat} {i : Input k} (b : i.Board)
    (z : i.Command) (e : b.sheet.first = some z) :
    (machine k).update (.active i b) (.quiet ()) = some (.active i (b.turn z e)) :=
  advanceExact.mpr (Step.turn (C := controller k) (i := i) b z e)

/-- A complete board publishes its literal original output. -/
theorem actualPublish {k : Nat} {i : Input k} (b : i.Board)
    (e : b.sheet.first = none) :
    (machine k).update (.active i b) (.quiet ()) = some (.published i i.result) := by
  change QuietTerminal.advance (.active i b : State (controller k)) = _
  have h : Step (controller k) (.active i b) (.published i ((b.print e).val)) :=
    Step.publish (C := controller k) b e
  rw [(b.print e).property] at h
  exact advanceExact.mpr h

/-- Actual finite run, not only a terminal implication: the exact
well-founded relation used by the original Board.play pays for every
selected command until the actual publication. -/
theorem boardPublishes {k : Nat} (h : 1 < k) {i : Input k} (b : i.Board) :
    ∃ ls, Trace (target h) (.active i b) ls (.published i i.result) := by
  cases e : b.sheet.first with
  | none =>
    refine ⟨[.quiet ()],.cons ?_ (.nil _)⟩
    exact advanceExact.mp (actualPublish b e)
  | some z =>
    obtain ⟨ls, hs⟩ := boardPublishes h (b.turn z e)
    exact ⟨.quiet () :: ls,.cons (Step.turn (C := controller k) (i := i) b z e) hs⟩
termination_by b
decreasing_by exact StockSponsor.Live.decreases i.high e

theorem actualSuccessfulRun {k : Nat} (h : 1 < k) (i : Input k) :
    ∃ ls, Trace (target h) ((machine k).view ((machine k).init (.original i))) ls
      (.published i i.result) ∧ (target h).normal (.original i) (.guarded i i.result) :=
  let ⟨ls,e⟩ := boardPublishes h (Input.Board.first i)
  ⟨ls,e,rfl,i.audited⟩

/-- A genuinely reached finished occurrence, not a terminal
implication whose premise is never realized. -/
theorem actualPublishedInvariant {k : Nat} (h : 1 < k) (i : Input k) :
    (machine k).invariant (.original i) (.published i i.result) ∧
    (target h).finished (.published i i.result) (.guarded i i.result) := by
  let r := StockSponsor.Live.run i.high i.handle
  let b : i.Board := ⟨r.result,r.log,r.actual⟩
  have e : b.sheet.first = none := b.sheet.closed.mpr r.closed
  exact ⟨⟨rfl,b,e,(b.print e).property.symm⟩,rfl⟩

#print axioms actualTerminalNormalization
#print axioms actualCompilation
#print axioms actualCertificate
#print axioms actualCorrespondence
#print axioms actualJudgment
#print axioms actualTurn
#print axioms actualPublish
#print axioms boardPublishes
#print axioms actualSuccessfulRun
#print axioms actualPublishedInvariant
end OrdinalAnalysisAdapters.GuardedTerminal
