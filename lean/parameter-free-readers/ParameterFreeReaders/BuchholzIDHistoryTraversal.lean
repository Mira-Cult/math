import ParameterFreeReaders.BuchholzIDHistoryCoherence

namespace ParameterFreeReaders.Buchholz.ID
open ParameterFreeReaders.Buchholz

/-- A proof-traversal state has a genuine logical index and an actual
legal label bounded in a fixed finite conventional cut. -/
structure HistoryState (B : Bank) (truth : Nat → List Nat → Bool) (r : Nat)
    (xs : List Nat) (m k : Nat) where
  source : LegalNormalizedState B truth
  index : LogicalIndex B truth 0 source.raw.proof
  marked : MarkedSequent truth r xs (source.raw.proof.sequent B)
  bound : LT source.raw.term (D 0 (Buchholz.B m k))

def HistoryState.plan {B truth r xs m k} (s : HistoryState B truth r xs m k) : Option Nat :=
  historyPlan truth xs (s.source.raw.proof.expose B truth)

theorem HistoryState.planCorrect {B truth r xs m k}
    (s : HistoryState B truth r xs m k) (hB : B.scoped)
    (hOp : B.operator 0=accessibilityOperator r) (hx : HistoryValid truth r xs) :
    match s.plan with
    | none => Suspended r xs (s.source.raw.proof.expose B truth)
    | some n => ∃ q,ActualChoice B truth s.source.raw.proof n q ∧
      MarkedSequent truth r xs (q.sequent B) := by
  have hd := s.source.raw.proof.exposeDegreeLE B truth
  rw [s.index.degreeZero] at hd
  exact historyPlanCorrect B truth r hOp xs hx _ _
    (s.source.raw.proof.exposeGood B hB truth s.index.valid s.index.closed)
    s.marked (s.source.raw.proof.exposeComplete B truth) (Nat.eq_zero_of_le_zero hd)
    (Proof.indexExposed B hB truth s.index).1

theorem HistoryState.principalMarked {B truth r xs m k}
    (s : HistoryState B truth r xs m k) (hB : B.scoped) :
    ∀ a∈(s.source.raw.proof.expose B truth).principal,Marked truth r xs a := by
  have hg := s.source.raw.proof.exposeGood B hB truth s.index.valid s.index.closed
  generalize he : s.source.raw.proof.expose B truth=e at hg ⊢
  cases e with
  | ax Δ => exact s.marked.sub hg.2
  | ordinary rule p => exact s.marked.sub hg.2.1
  | rep | high => intro a ha; cases ha

structure HistorySuccessor {B truth r xs m k} (s : HistoryState B truth r xs m k) (n : Nat) where
  child : LegalChild s.source
  stepEq : s.source.step n=some child
  next : HistoryState B truth r xs m k
  sourceEq : next.source=child.next

theorem HistorySuccessor.strict {B truth r xs m k} {s : HistoryState B truth r xs m k} {n : Nat}
    (c : HistorySuccessor s n) : LT c.next.source.raw.term s.source.raw.term := by
  rw [c.sourceEq]
  exact c.child.strict

/-- Actual executable next state; proof of totality comes from
historyPlanCorrect, not a choice of a proof satisfying the plan. -/
def HistoryState.follow {B truth r xs m k}
    (s : HistoryState B truth r xs m k) (hB : B.scoped)
    (hOp : B.operator 0=accessibilityOperator r) (hx : HistoryValid truth r xs)
    (n : Nat) (hn : s.plan=some n) : HistorySuccessor s n :=
  match hs : s.source.step n with
  | none => False.elim (by
      have h := s.planCorrect hB hOp hx
      rw [hn] at h
      obtain ⟨q,hq,_⟩ := h
      obtain ⟨c,hc,_⟩ := s.source.stepMatches n q hq
      rw [hs] at hc
      cases hc)
  | some c =>
    have hvalid : LogicalIndex B truth 0 c.next.raw.proof ∧
        MarkedSequent truth r xs (c.next.raw.proof.sequent B) := by
      have h := s.planCorrect hB hOp hx
      rw [hn] at h
      obtain ⟨q,hq,hmark⟩ := h
      obtain ⟨d,hd,he⟩ := s.source.stepMatches n q hq
      have he' : d=c := by rw [hs] at hd; exact Option.some.inj hd.symm
      subst d
      rw [he]
      exact ⟨hq.index hB s.index,hmark⟩
    ⟨c,hs,⟨c.next,hvalid.1,hvalid.2,trans c.strict s.bound⟩,rfl⟩

/-- The plan path relation remembers exactly the selected source
steps, so prefix coherence can be proved without inspecting a
well-founded recursor's implementation. -/
inductive PlanPath (B : Bank) (truth : Nat → List Nat → Bool) (xs : List Nat) :
    LegalNormalizedState B truth → List Nat → LegalNormalizedState B truth → Prop where
  | same (s) : PlanPath B truth xs s [] s
  | step {s : LegalNormalizedState B truth} {n : Nat} {c : LegalChild s}
      {ns : List Nat} {t : LegalNormalizedState B truth} :
      historyPlan truth xs (s.raw.proof.expose B truth)=some n →
      s.step n=some c → PlanPath B truth xs c.next ns t →
      PlanPath B truth xs s (n::ns) t

theorem PlanPath.walk {B truth xs} {s t : LegalNormalizedState B truth} {ns : List Nat}
    (h : PlanPath B truth xs s ns t) : s.walk ns=some t := by
  induction h with
  | same => rfl
  | step hp hs rest ih => simp [LegalNormalizedState.walk,hs,ih]

theorem PlanPath.bound {B truth xs} {s t : LegalNormalizedState B truth} {ns : List Nat}
    (h : PlanPath B truth xs s ns t) : t=s ∨ LT t.raw.term s.raw.term := by
  induction h with
  | same => exact Or.inl rfl
  | step hp hs rest ih =>
    apply Or.inr
    rcases ih with he|hlt
    · rw [he]; exact LegalChild.strict _
    · exact trans hlt (LegalChild.strict _)

structure HistoryResult {B truth r xs m k} (s : HistoryState B truth r xs m k) where
  final : HistoryState B truth r xs m k
  stopped : final.plan=none
  indices : List Nat
  traversed : PlanPath B truth xs s.source indices final.source

def HistoryState.key {B truth r xs m k} (s : HistoryState B truth r xs m k) :
    {t : Term // Legal t ∧ LT t (D 0 (Buchholz.B m k))} :=
  ⟨s.source.raw.term,s.source.legal,s.bound⟩

theorem historyTraversalWF {B truth r xs m k} (hm : 0<m) :
    WellFounded (fun a b : HistoryState B truth r xs m k=>LT a.source.raw.term b.source.raw.term) :=
  InvImage.wf HistoryState.key (finiteCutWF m k hm)

/-- Total marked-context traversal. It uses the fixed actual numerical
plan until the first missing reply, with recursion justified by the
already verified finite conventional cut comparison. -/
def HistoryState.run {B truth r xs m k} (hm : 0<m)
    (hB : B.scoped) (hOp : B.operator 0=accessibilityOperator r)
    (hx : HistoryValid truth r xs) :
    (s : HistoryState B truth r xs m k) → HistoryResult s :=
  (historyTraversalWF hm).fix fun s rec=>
    match hs : s.plan with
    | none => ⟨s,hs,[],.same _⟩
    | some n =>
      let c := s.follow hB hOp hx n hs
      let out := rec c.next c.strict
      ⟨out.final,out.stopped,n::out.indices,
        .step hs c.stepEq (by rw [←c.sourceEq]; exact out.traversed)⟩

theorem HistoryResult.suspended {B truth r xs m k}
    {s : HistoryState B truth r xs m k} (o : HistoryResult s)
    (hB : B.scoped) (hOp : B.operator 0=accessibilityOperator r)
    (hx : HistoryValid truth r xs) :
    Suspended r xs (o.final.source.raw.proof.expose B truth) := by
  have h := o.final.planCorrect hB hOp hx
  rw [o.stopped] at h
  exact h

#print axioms HistoryState.run
#print axioms HistoryResult.suspended

end ParameterFreeReaders.Buchholz.ID
