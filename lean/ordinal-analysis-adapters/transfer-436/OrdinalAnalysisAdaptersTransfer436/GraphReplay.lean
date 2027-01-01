import OrdinalAnalysisAdapters436.GradedClocks
import PaidScripts.Graph.Boundary
import OrdinalAnalysis.Capability.Reduction

/-!
Search terms · physical graph clock | named query ports | chronological replay |
strict machine descent | cofinal siblings | legal replies

This is the physical replay component. A job starts at a legal prefix.
An address is the entire history **before** one ask, including private
digits. A quiet label retains its control digit even at a silent operation.
The machine replays the word with the published transition function. Its
target describes enabled labels by the head instruction of that replay.
The source here is a replay request, with no proof editing or contradiction
interface. No result about proof compilation or normalization is inferred.
-/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters436.GraphReplay
open OrdinalAnalysis OrdinalAnalysis.Operational
open Aperture.KB (Word)
open Aperture.Graded (start clock step clockLabel)
open Aperture.Graded.Wide (literalOrder)
open StockSponsor.Graph
open Capability.Reduction

abbrev sig : Signature where
  Source := Word
  Judgment := GState
  Program := Word
  State := Word
  View := Word
  Arm := Nat
  Port := Word
  Reply := Nat

variable (g d : Nat)

abbrev replay := follow g d start
abbrev valid (w : Word) := (replay g d w).isSome = true

/-- A finished replay may be blocked. Progress alone does not certify delivery. -/
theorem blockedLeaf : replay g d [1,1,0] = some .blocked := rfl

def enabled (h : Word) (l : Label sig) (y : Word) : Prop :=
  ∃ x op k a, replay g d h = some (.run x (op :: k)) ∧
    l = (match clockLabel op a with
         | .reply _ => .answer h a
         | _ => .quiet a) ∧ y = h ++ [a]

def target : Target sig where
  source := valid g d
  contradiction _ := False
  infer := replay g d
  ordinaryWitness := ⟨[],start,rfl,rfl⟩
  typed p q := p = q ∧ valid g d p
  enters p w := p = w
  step := enabled g d
  waiting h p := p = h ∧ Nonempty (Port g d h)
  owns job h p := job <+: p ∧ p = h ∧ Nonempty (Port g d p)
  legalReply h p _ := p = h ∧ Nonempty (Port g d h)
  finished h q := h = q ∧ (replay g d h = some .blocked ∨ ∃ x, replay g d h = some (.run x []))
  belongs job h := job <+: h ∧ valid g d h
  consumed h p := p <+: h ∧ p.length < h.length ∧ Nonempty (Port g d p)
  edit _ _ _ := False
  owed _ _ _ := False
  normal job q := job <+: q ∧ (replay g d q = some .blocked ∨ ∃ x, replay g d q = some (.run x []))
  observeEdit _ _ _ _ _ _ _ := False

def update (h : Word) (l : Label sig) : Option Word :=
  match replay g d h with
  | some (.run _ (op :: _)) =>
    let a : Nat := match l with | .quiet a | .answer _ a => a
    match op, l with
    | .ask _, .answer p _ => if p = h then some (h ++ [a]) else none
    | .ask _, _ => none
    | _, .quiet _ => some (h ++ [a])
    | _, _ => none
  | _ => none

def machine : Machine sig where
  compile := id
  init := id
  view := id
  update := update g d
  valid := valid g d
  invariant job w := job <+: w ∧ valid g d w

theorem next {w : Word} {l : Label sig} {y : Word} (e : enabled g d w l y) :
    update g d w l = some y ∧ w <+: y ∧ w.length < y.length ∧ valid g d y ∧
    literalOrder.lt (index g d y) (index g d w) := by
  obtain ⟨x,op,k,a,hit,rfl,rfl⟩ := e
  have run : replay g d (w ++ [a]) = some (step (clock g d) x k a op) := by
    rw [replay, follow_append hit]
    rfl
  refine ⟨?_,List.prefix_append _ _, by simp, by rw [valid, run]; rfl, snoc_lt hit run⟩
  unfold update
  rw [hit]
  cases op <;> simp [clockLabel]

theorem validUpdate {w : Word} {l : Label sig} {y : Word}
    (e : update g d w l = some y) : enabled g d w l y := by
  unfold update at e
  split at e
  · rename_i x op k hit
    cases l with
    | quiet a =>
      refine ⟨x,op,k,a,hit,?_⟩
      cases op <;> simp_all [clockLabel]
    | answer p a =>
      refine ⟨x,op,k,a,hit,?_⟩
      cases op <;> simp_all [clockLabel]
  · contradiction

theorem isReply {h p y : Word} {a : Nat} (e : enabled g d h (.answer p a) y) :
    p = h ∧ Nonempty (Port g d h) := by
  obtain ⟨x,op,k,n,hit,hl,_⟩ := e
  cases op <;> try contradiction
  exact ⟨by cases hl; rfl, ⟨⟨x,_,k,hit⟩⟩⟩

theorem answer {h : Word} (p : Port g d h) (a : Nat) :
    enabled g d h (.answer h a) (h ++ [a]) :=
  ⟨p.x,.ask p.f,p.stack,a,p.hit,rfl,rfl⟩

theorem certificate : CertificateSpec (target g d) (machine g d) where
  initial _ h := ⟨⟨List.prefix_refl _,h⟩,h⟩
  preserved _ _ _ _ h e := by
    obtain ⟨_,u,_,v,_⟩ := next g d (validUpdate g d e)
    exact ⟨⟨h.1.trans u,v⟩,v⟩

theorem correspondence : CorrespondenceSpec (target g d) (machine g d) where
  actual _ _ h := h
  forward _ _ _ _ _ e := validUpdate g d e
  complete job x l y h e := by
    have t := (next g d e).1
    exact ⟨y,t,(certificate g d).preserved job x l y h t |>.1,
      (next g d e).2.2.2.1,rfl⟩
  noFakeReply job x p n y h e := by
    obtain ⟨rfl,q⟩ := isReply g d e
    obtain ⟨_,u,l,_⟩ := next g d e
    exact ⟨⟨rfl,q⟩,⟨h.1,rfl,q⟩,⟨rfl,q⟩,fun r => Nat.lt_irrefl _ r.2.1,u,l,q⟩
  keepsConsumed _ _ _ _ _ _ e c :=
    ⟨c.1.trans (next g d e).2.1,Nat.lt_trans c.2.1 (next g d e).2.2.1,c.2.2⟩
  allReplies _ _ _ n _ w _ := by
    obtain ⟨rfl,⟨p⟩⟩ := w
    exact ⟨_,answer g d p n⟩

theorem progress : RuntimeProgress (target g d) (machine g d) := by
  intro job x h
  obtain ⟨s,e⟩ := Option.isSome_iff_exists.mp h.2
  cases s with
  | blocked => exact .inr (.inr ⟨x,rfl,.inl e⟩)
  | run b k =>
    cases k with
    | nil => exact .inr (.inr ⟨x,rfl,.inr ⟨b,e⟩⟩)
    | cons op k =>
      cases op with
      | ask f => exact .inr (.inl ⟨x,rfl,⟨⟨b,f,k,e⟩⟩⟩)
      | _ => exact .inl ⟨0,_,b,_,k,0,e,rfl,rfl⟩

open OrdinalAnalysisAdapters.GradedClocks

def rank : RankSpec (machine g d) literalHistories where
  quote := index g d
  legal h v := (index_legal g d h).mpr v
  strict _ _ _ _ _ e := (next g d (validUpdate g d e)).2.2.2.2

def limit (h p : Word) : Prop := Nonempty (Port g d p) ∧ h = p
def child (h _ : Word) (n : Nat) := h ++ [n]

theorem liveLimit : (machine g (d+1)).invariant [] gateWord ∧
    (target g (d+1)).waiting gateWord gateWord ∧ limit g (d+1) gateWord gateWord := by
  have v : valid g (d+1) gateWord := by
    unfold valid replay
    rw [(gate g d).hit]
    rfl
  exact ⟨⟨List.nil_prefix,v⟩,⟨rfl,⟨gate g d⟩⟩,⟨gate g d⟩,rfl⟩

theorem limitReply : LimitReplyLegal (target g d) (machine g d) (limit g d) :=
  fun _ _ _ _ _ w _ => w

theorem limitChild : LimitChildRealized (target g d) (machine g d) (limit g d) child := by
  rintro _ _ _ n _ ⟨rfl,⟨p⟩⟩ _
  exact (next g d (answer g d p n)).1

theorem decreasing :
    LimitChildDecreases (target g d) (machine g d) literalHistories (index g d) (limit g d) child :=
  fun job x p a h w l => (rank g d).strict job x _ _ h (limitChild g d job x p a h w l)

theorem increasing :
    LimitChildrenIncreasing (target g d) (machine g d) literalOrder.lt (index g d)
      (limit g d) Nat.lt child := by
  rintro _ _ _ m n _ ⟨_,⟨p⟩⟩ _ e
  exact (p.increasing m n).mpr e

theorem cofinal :
    LimitChildrenCofinal (target g d) (machine g d) literalOrder.lt (index g d) (limit g d) child := by
  rintro _ _ _ y _ ⟨_,⟨p⟩⟩ _ lo
  exact ⟨y+1,.inr (p.cofinal lo)⟩

theorem runtimeCorrespondence : RuntimeCorrespondence (target g d) (machine g d) :=
  runtime_ofCorrespondence (correspondence g d)

theorem stepSimulationComplete : StepSimulationComplete (target g d) (machine g d) :=
  complete_ofCorrespondence (correspondence g d)

theorem stepSimulationForward : StepSimulationForward (target g d) (machine g d) :=
  forward_ofCorrespondence (correspondence g d)

theorem replyAtWaitingPort : ReplyAtWaitingPort (target g d) (machine g d) :=
  waiting_ofCorrespondence (correspondence g d)

theorem replyOwnership : ReplyOwnership (target g d) (machine g d) :=
  ownership_ofCorrespondence (correspondence g d)

theorem replyLegality : ReplyLegality (target g d) (machine g d) :=
  replyLegal_ofCorrespondence (correspondence g d)

theorem replyFreshness : ReplyFreshness (target g d) (machine g d) :=
  replyFresh_ofCorrespondence (correspondence g d)

theorem replyConsumption : ReplyConsumption (target g d) (machine g d) :=
  replyConsumed_ofCorrespondence (correspondence g d)

theorem consumptionMonotone : ConsumptionMonotone (target g d) (machine g d) :=
  keepsConsumed_ofCorrespondence (correspondence g d)

theorem everyLegalReply : EveryLegalReply (target g d) (machine g d) :=
  allReplies_ofCorrespondence (correspondence g d)

theorem initialInvariant : InitialInvariant (target g d) (machine g d) :=
  initialInvariant_ofCertificate (certificate g d)

theorem initialValidity : InitialValidity (target g d) (machine g d) :=
  initialValidity_ofCertificate (certificate g d)

theorem invariantPreservation : InvariantPreservation (machine g d) :=
  invariant_ofCertificate (certificate g d)

theorem validityPreservation : ValidityPreservation (machine g d) :=
  validity_ofCertificate (certificate g d)

theorem quoteLegality : QuoteLegality (machine g d) literalHistories (index g d) :=
  quoteLegal_ofRankSpec (rank g d)

theorem strictMachineDescent : StrictMachineDescent (machine g d) literalHistories (index g d) :=
  strict_ofRankSpec (rank g d)

/-- Successful histories of one and the same run request can have
different final codes, even with identical returned configurations.
This obstruction concerns the literal quote, not all modifications. -/
theorem noTerminalZero (z : Nat) :
    ¬ Capability.Reduction.TerminalZero (target g d) (machine g d) (rank g d) z := by
  intro h
  have endAt (n : Nat) : index g d [0,0,n] = z := by
    have done : replay g d [0,0,n] = some (.run (Aperture.Graded.wrap d .dot) []) := rfl
    have ok : valid g d [0,0,n] := by rw [valid,done]; rfl
    exact h.terminal [] [0,0,n] [0,0,n] ⟨List.nil_prefix,ok⟩ ⟨rfl,.inr ⟨_,done⟩⟩
  have q := congrArg (fun i => Aperture.KB.unpack (i+1)) ((endAt 0).trans (endAt 1).symm)
  simp [index_word] at q

end OrdinalAnalysisAdapters436.GraphReplay
