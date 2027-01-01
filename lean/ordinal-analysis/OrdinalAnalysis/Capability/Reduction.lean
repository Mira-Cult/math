import OrdinalAnalysis.Families
import OrdinalAnalysis.Capability.SourceTransport
import OrdinalAnalysis.EffectiveComparison

set_option autoImplicit false
namespace OrdinalAnalysis

open Operational
universe u v w

/-! Canonical reduction capability contracts. The individual obligations are independently instantiable. -/

/-- Canonical name for the previously published contract; the old type remains for existing consumers. -/
abbrev Capability.Reduction.DescentSpec := @OrdinalAnalysis.DescentSpec

/-- Canonical name for the previously published contract; the old type remains for existing consumers. -/
abbrev Capability.Reduction.RootedAccessibility := @OrdinalAnalysis.Operational.RootedAccessibility

/-- Canonical name for the previously published contract; the old type remains for existing consumers. -/
abbrev Capability.Reduction.TerminalZero := @OrdinalAnalysis.Operational.TerminalZero

abbrev Capability.Reduction.CompilerExactDomain {Input : Type u} {Output : Input → Type v} (admitted : Input → Prop) (compile : (i : Input) → Option (Output i)) : Prop :=
  ∀ i, (compile i).isSome = true ↔ admitted i

theorem Capability.Reduction.domain_ofCheckedCompiler {Input : Type u} {Output : Input → Type v} {admitted : Input → Prop} {valid : (i : Input) → Output i → Prop} (C : CheckedCompiler Input Output admitted valid) : Capability.Reduction.CompilerExactDomain admitted C.compile :=
  C.exact

abbrev Capability.Reduction.CompilerOutputSound {Input : Type u} {Output : Input → Type v} (valid : (i : Input) → Output i → Prop) (compile : (i : Input) → Option (Output i)) : Prop :=
  ∀ i o, compile i = some o → valid i o

theorem Capability.Reduction.sound_ofCheckedCompiler {Input : Type u} {Output : Input → Type v} {admitted : Input → Prop} {valid : (i : Input) → Output i → Prop} (C : CheckedCompiler Input Output admitted valid) : Capability.Reduction.CompilerOutputSound valid C.compile :=
  C.sound

abbrev Capability.Reduction.CompiledTyping {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p, T.source p → T.typed p (M.compile p)

theorem Capability.Reduction.typed_ofCompilationSpec {S : Signature} {T : Target S} {M : Machine S} (H : CompilationSpec T M) : Capability.Reduction.CompiledTyping T M :=
  fun p h => (H.total p h).1

abbrev Capability.Reduction.CompiledEntry {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p, T.source p → T.enters (M.compile p) (M.view (M.init p))

theorem Capability.Reduction.entry_ofCompilationSpec {S : Signature} {T : Target S} {M : Machine S} (H : CompilationSpec T M) : Capability.Reduction.CompiledEntry T M :=
  fun p h => (H.total p h).2

abbrev Capability.Reduction.RuntimeCorrespondence {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x, M.invariant p x → T.belongs (M.compile p) (M.view x)

theorem Capability.Reduction.runtime_ofCorrespondence {S : Signature} {T : Target S} {M : Machine S} (H : CorrespondenceSpec T M) : Capability.Reduction.RuntimeCorrespondence T M :=
  H.actual

abbrev Capability.Reduction.StepSimulationForward {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x l y, M.invariant p x → M.update x l = some y →
    T.step (M.view x) l (M.view y)

theorem Capability.Reduction.forward_ofCorrespondence {S : Signature} {T : Target S} {M : Machine S} (H : CorrespondenceSpec T M) : Capability.Reduction.StepSimulationForward T M :=
  H.forward

abbrev Capability.Reduction.StepSimulationComplete {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x l y, M.invariant p x → T.step (M.view x) l y →
    ∃ z, M.update x l = some z ∧ M.invariant p z ∧ M.valid z ∧ M.view z = y

theorem Capability.Reduction.complete_ofCorrespondence {S : Signature} {T : Target S} {M : Machine S} (H : CorrespondenceSpec T M) : Capability.Reduction.StepSimulationComplete T M :=
  H.complete

abbrev Capability.Reduction.ReplyAtWaitingPort {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x port n y, M.invariant p x → T.step (M.view x) (.answer port n) y →
    T.waiting (M.view x) port

theorem Capability.Reduction.waiting_ofCorrespondence {S : Signature} {T : Target S} {M : Machine S} (H : CorrespondenceSpec T M) : Capability.Reduction.ReplyAtWaitingPort T M :=
  fun p x port n y h e => (H.noFakeReply p x port n y h e).1

abbrev Capability.Reduction.ReplyOwnership {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x port n y, M.invariant p x → T.step (M.view x) (.answer port n) y →
    T.owns (M.compile p) (M.view x) port

theorem Capability.Reduction.ownership_ofCorrespondence {S : Signature} {T : Target S} {M : Machine S} (H : CorrespondenceSpec T M) : Capability.Reduction.ReplyOwnership T M :=
  fun p x port n y h e => (H.noFakeReply p x port n y h e).2.1

abbrev Capability.Reduction.ReplyLegality {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x port n y, M.invariant p x → T.step (M.view x) (.answer port n) y →
    T.legalReply (M.view x) port n

theorem Capability.Reduction.replyLegal_ofCorrespondence {S : Signature} {T : Target S} {M : Machine S} (H : CorrespondenceSpec T M) : Capability.Reduction.ReplyLegality T M :=
  fun p x port n y h e => (H.noFakeReply p x port n y h e).2.2.1

abbrev Capability.Reduction.ReplyFreshness {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x port n y, M.invariant p x → T.step (M.view x) (.answer port n) y →
    ¬ T.consumed (M.view x) port

theorem Capability.Reduction.replyFresh_ofCorrespondence {S : Signature} {T : Target S} {M : Machine S} (H : CorrespondenceSpec T M) : Capability.Reduction.ReplyFreshness T M :=
  fun p x port n y h e => (H.noFakeReply p x port n y h e).2.2.2.1

abbrev Capability.Reduction.ReplyConsumption {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x port n y, M.invariant p x → T.step (M.view x) (.answer port n) y →
    T.consumed y port

theorem Capability.Reduction.replyConsumed_ofCorrespondence {S : Signature} {T : Target S} {M : Machine S} (H : CorrespondenceSpec T M) : Capability.Reduction.ReplyConsumption T M :=
  fun p x port n y h e => (H.noFakeReply p x port n y h e).2.2.2.2

abbrev Capability.Reduction.ConsumptionMonotone {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x l y port, M.invariant p x → T.step (M.view x) l y → T.consumed (M.view x) port → T.consumed y port

theorem Capability.Reduction.keepsConsumed_ofCorrespondence {S : Signature} {T : Target S} {M : Machine S} (H : CorrespondenceSpec T M) : Capability.Reduction.ConsumptionMonotone T M :=
  H.keepsConsumed

abbrev Capability.Reduction.EveryLegalReply {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x port n, M.invariant p x → T.waiting (M.view x) port →
    T.legalReply (M.view x) port n → ∃ y, T.step (M.view x) (.answer port n) y

theorem Capability.Reduction.allReplies_ofCorrespondence {S : Signature} {T : Target S} {M : Machine S} (H : CorrespondenceSpec T M) : Capability.Reduction.EveryLegalReply T M :=
  H.allReplies

abbrev Capability.Reduction.RuntimeProgress {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x, M.invariant p x → (∃ i y, T.step (M.view x) (.quiet i) y) ∨
    (∃ port, T.waiting (M.view x) port) ∨ (∃ q, T.finished (M.view x) q)

theorem Capability.Reduction.progress_ofProgressSpec {S : Signature} {T : Target S} {M : Machine S} (H : ProgressSpec T M) : Capability.Reduction.RuntimeProgress T M :=
  H.progress

abbrev Capability.Reduction.TerminalNormalization {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x q, M.invariant p x → T.finished (M.view x) q → T.normal p q

theorem Capability.Reduction.normal_ofProgressSpec {S : Signature} {T : Target S} {M : Machine S} (H : ProgressSpec T M) : Capability.Reduction.TerminalNormalization T M :=
  fun p x q h t => (H.terminal p x q h t).1

abbrev Capability.Reduction.TerminalJudgmentPreserved {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x q, M.invariant p x → T.finished (M.view x) q → T.infer p = T.infer q

theorem Capability.Reduction.judgment_ofProgressSpec {S : Signature} {T : Target S} {M : Machine S} (H : ProgressSpec T M) : Capability.Reduction.TerminalJudgmentPreserved T M :=
  fun p x q h t => (H.terminal p x q h t).2

abbrev Capability.Reduction.ContradictionCannotFinish {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x q, T.contradiction p → M.invariant p x → ¬ T.finished (M.view x) q

theorem Capability.Reduction.badTerminal_ofProgressSpec {S : Signature} {T : Target S} {M : Machine S} (H : ProgressSpec T M) : Capability.Reduction.ContradictionCannotFinish T M :=
  H.badTerminal

abbrev Capability.Reduction.InitialInvariant {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p, T.source p → M.invariant p (M.init p)

theorem Capability.Reduction.initialInvariant_ofCertificate {S : Signature} {T : Target S} {M : Machine S} (H : CertificateSpec T M) : Capability.Reduction.InitialInvariant T M :=
  fun p h => (H.initial p h).1

abbrev Capability.Reduction.InitialValidity {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p, T.source p → M.valid (M.init p)

theorem Capability.Reduction.initialValidity_ofCertificate {S : Signature} {T : Target S} {M : Machine S} (H : CertificateSpec T M) : Capability.Reduction.InitialValidity T M :=
  fun p h => (H.initial p h).2

abbrev Capability.Reduction.InvariantPreservation {S : Signature} (M : Machine S) : Prop :=
  ∀ p x l z, M.invariant p x → M.update x l = some z → M.invariant p z

theorem Capability.Reduction.invariant_ofCertificate {S : Signature} {T : Target S} {M : Machine S} (H : CertificateSpec T M) : Capability.Reduction.InvariantPreservation M :=
  fun p x l z h e => (H.preserved p x l z h e).1

abbrev Capability.Reduction.ValidityPreservation {S : Signature} (M : Machine S) : Prop :=
  ∀ p x l z, M.invariant p x → M.update x l = some z → M.valid z

theorem Capability.Reduction.validity_ofCertificate {S : Signature} {T : Target S} {M : Machine S} (H : CertificateSpec T M) : Capability.Reduction.ValidityPreservation M :=
  fun p x l z h e => (H.preserved p x l z h e).2

abbrev Capability.Reduction.ContradictionAdmission {S : Signature} (T : Target S) : Prop :=
  ∀ p, T.contradiction p → T.source p

theorem Capability.Reduction.contradictionAdmission_ofOperational {S : Signature} {T : Target S} {M : Machine S} (H : OperationalSpec T M) : Capability.Reduction.ContradictionAdmission T :=
  H.contradictionSource

abbrev Capability.Reduction.EditScope {S : Signature} (M : Machine S) (selected : S.Source → S.State → S.Port → S.Source → S.Source → Prop) : Prop :=
  ∀ p x port before after, selected p x port before after → M.invariant p x

theorem Capability.Reduction.editScope_ofGentzen {S : Signature} {T : Target S} {M : Machine S} (G : GentzenSpec T M) : Capability.Reduction.EditScope M G.selected :=
  fun p x port b a h => (G.sound p x port b a h).1

abbrev Capability.Reduction.ActualSourceEdit {S : Signature} (T : Target S) (selected : S.Source → S.State → S.Port → S.Source → S.Source → Prop) : Prop :=
  ∀ p x port before after, selected p x port before after → T.edit before port after

theorem Capability.Reduction.edit_ofGentzen {S : Signature} {T : Target S} {M : Machine S} (G : GentzenSpec T M) : Capability.Reduction.ActualSourceEdit T G.selected :=
  fun p x port b a h => (G.sound p x port b a h).2.1

abbrev Capability.Reduction.EditJudgmentPreservation {S : Signature} (T : Target S) (selected : S.Source → S.State → S.Port → S.Source → S.Source → Prop) : Prop :=
  ∀ p x port before after, selected p x port before after →
    ∃ q, T.infer before = some q ∧ T.infer after = some q

theorem Capability.Reduction.editJudgment_ofGentzen {S : Signature} {T : Target S} {M : Machine S} (G : GentzenSpec T M) : Capability.Reduction.EditJudgmentPreservation T G.selected :=
  fun p x port b a h => (G.sound p x port b a h).2.2.1

abbrev Capability.Reduction.NonemptyEditHistory {S : Signature} (T : Target S) (M : Machine S) (selected : S.Source → S.State → S.Port → S.Source → S.Source → Prop) : Prop :=
  ∀ p x port before after, selected p x port before after →
    ∃ (ls : List (Label S)) (z : S.State), ls ≠ [] ∧ Trace T (M.view x) ls (M.view z) ∧
      M.invariant p z ∧ T.observeEdit (M.compile p) (M.view x) ls (M.view z) port before after

theorem Capability.Reduction.editHistory_ofGentzen {S : Signature} {T : Target S} {M : Machine S} (G : GentzenSpec T M) : Capability.Reduction.NonemptyEditHistory T M G.selected :=
  fun p x port b a h => (G.sound p x port b a h).2.2.2

abbrev Capability.Reduction.EveryOwedEdit {S : Signature} (T : Target S) (M : Machine S) (selected : S.Source → S.State → S.Port → S.Source → S.Source → Prop) : Prop :=
  ∀ p x port before, M.invariant p x → T.owed (M.view x) port before → ∃ after, selected p x port before after

theorem Capability.Reduction.allEdits_ofGentzen {S : Signature} {T : Target S} {M : Machine S} (G : GentzenSpec T M) : Capability.Reduction.EveryOwedEdit T M G.selected :=
  G.covers

abbrev Capability.Reduction.QuoteLegality {S : Signature} (M : Machine S) {Code : Type} (O : Order Code) (quote : S.State → Code) : Prop :=
  ∀ x, M.valid x → O.legal (quote x)

theorem Capability.Reduction.quoteLegal_ofRankSpec {S : Signature} {M : Machine S} {Code : Type} {O : Order Code} (R : RankSpec M O) : Capability.Reduction.QuoteLegality M O R.quote :=
  R.legal

abbrev Capability.Reduction.StrictMachineDescent {S : Signature} (M : Machine S) {Code : Type} (O : Order Code) (quote : S.State → Code) : Prop :=
  ∀ p x l y, M.invariant p x → M.update x l = some y → O.before (quote y) (quote x)

theorem Capability.Reduction.strict_ofRankSpec {S : Signature} {M : Machine S} {Code : Type} {O : Order Code} (R : RankSpec M O) : Capability.Reduction.StrictMachineDescent M O R.quote :=
  R.strict

abbrev Capability.Reduction.DriverInitialization {S : Signature} (M : Machine S) (choose : S.Source → Nat → S.State) : Prop :=
  ∀ p, choose p 0 = M.init p

theorem Capability.Reduction.driverInit_ofDriverSpec {S : Signature} {T : Target S} {M : Machine S} (D : DriverSpec T M) : Capability.Reduction.DriverInitialization M D.choose :=
  D.runZero

abbrev Capability.Reduction.DriverProgress {S : Signature} (T : Target S) (M : Machine S) (choose : S.Source → Nat → S.State) (select : S.State → Label S) : Prop :=
  ∀ p n, T.contradiction p → M.update (choose p n) (select (choose p n)) = some (choose p (n+1))

theorem Capability.Reduction.driverStep_ofDriverSpec {S : Signature} {T : Target S} {M : Machine S} (D : DriverSpec T M) : Capability.Reduction.DriverProgress T M D.choose D.selectLabel :=
  D.runStep

abbrev Capability.Reduction.LimitReplyLegal {S : Signature} (T : Target S) (M : Machine S) (isLimit : S.View → S.Port → Prop) : Prop :=
  ∀ p x port n, M.invariant p x → T.waiting (M.view x) port → isLimit (M.view x) port → T.legalReply (M.view x) port n

theorem Capability.Reduction.limitReply_ofLimitSpec {S : Signature} {T : Target S} {M : Machine S} {Code A : Type} {O : Order Code} {R : RankSpec M O} {K : CalibrationTarget (S := S) A} {U : UpperCalibration O K} {isLimit : S.View → S.Port → Prop} {replyBefore : S.Reply → S.Reply → Prop} (L : LimitSpec T M R K U isLimit replyBefore) : Capability.Reduction.LimitReplyLegal T M isLimit :=
  fun p x port n h w l => (L.realized p x port n h w l).1

abbrev Capability.Reduction.LimitChildRealized {S : Signature} (T : Target S) (M : Machine S) (isLimit : S.View → S.Port → Prop) (child : S.State → S.Port → S.Reply → S.State) : Prop :=
  ∀ p x port n, M.invariant p x → T.waiting (M.view x) port → isLimit (M.view x) port → M.update x (.answer port n) = some (child x port n)

theorem Capability.Reduction.limitChild_ofLimitSpec {S : Signature} {T : Target S} {M : Machine S} {Code A : Type} {O : Order Code} {R : RankSpec M O} {K : CalibrationTarget (S := S) A} {U : UpperCalibration O K} {isLimit : S.View → S.Port → Prop} {replyBefore : S.Reply → S.Reply → Prop} (L : LimitSpec T M R K U isLimit replyBefore) : Capability.Reduction.LimitChildRealized T M isLimit L.child :=
  fun p x port n h w l => (L.realized p x port n h w l).2.1

abbrev Capability.Reduction.LimitChildDecreases {S : Signature} (T : Target S) (M : Machine S) {Code : Type} (O : Order Code) (quote : S.State → Code) (isLimit : S.View → S.Port → Prop) (child : S.State → S.Port → S.Reply → S.State) : Prop :=
  ∀ p x port n, M.invariant p x → T.waiting (M.view x) port → isLimit (M.view x) port → O.before (quote (child x port n)) (quote x)

theorem Capability.Reduction.limitDecrease_ofLimitSpec {S : Signature} {T : Target S} {M : Machine S} {Code A : Type} {O : Order Code} {R : RankSpec M O} {K : CalibrationTarget (S := S) A} {U : UpperCalibration O K} {isLimit : S.View → S.Port → Prop} {replyBefore : S.Reply → S.Reply → Prop} (L : LimitSpec T M R K U isLimit replyBefore) : Capability.Reduction.LimitChildDecreases T M O R.quote isLimit L.child :=
  fun p x port n h w l => (L.realized p x port n h w l).2.2

abbrev Capability.Reduction.LimitChildrenIncreasing {S : Signature} (T : Target S) (M : Machine S) {A : Type} (lt : A → A → Prop) (rank : S.State → A) (isLimit : S.View → S.Port → Prop) (replyBefore : S.Reply → S.Reply → Prop) (child : S.State → S.Port → S.Reply → S.State) : Prop :=
  ∀ p x port m n, M.invariant p x → T.waiting (M.view x) port → isLimit (M.view x) port → replyBefore m n →
    lt (rank (child x port m)) (rank (child x port n))

theorem Capability.Reduction.limitIncreasing_ofLimitSpec {S : Signature} {T : Target S} {M : Machine S} {Code A : Type} {O : Order Code} {R : RankSpec M O} {K : CalibrationTarget (S := S) A} {U : UpperCalibration O K} {isLimit : S.View → S.Port → Prop} {replyBefore : S.Reply → S.Reply → Prop} (L : LimitSpec T M R K U isLimit replyBefore) : Capability.Reduction.LimitChildrenIncreasing T M K.lt (U.denote ∘ R.quote) isLimit replyBefore L.child :=
  L.increasing

abbrev Capability.Reduction.LimitChildrenCofinal {S : Signature} (T : Target S) (M : Machine S) {A : Type} (lt : A → A → Prop) (rank : S.State → A) (isLimit : S.View → S.Port → Prop) (child : S.State → S.Port → S.Reply → S.State) : Prop :=
  ∀ p x port a, M.invariant p x → T.waiting (M.view x) port → isLimit (M.view x) port →
    lt a (rank x) → ∃ n, a = rank (child x port n) ∨
      lt a (rank (child x port n))

theorem Capability.Reduction.limitCofinal_ofLimitSpec {S : Signature} {T : Target S} {M : Machine S} {Code A : Type} {O : Order Code} {R : RankSpec M O} {K : CalibrationTarget (S := S) A} {U : UpperCalibration O K} {isLimit : S.View → S.Port → Prop} {replyBefore : S.Reply → S.Reply → Prop} (L : LimitSpec T M R K U isLimit replyBefore) : Capability.Reduction.LimitChildrenCofinal T M K.lt (U.denote ∘ R.quote) isLimit L.child :=
  L.cofinal

abbrev Capability.Reduction.FamilyRootLegal {Index : Type u} {State : Type v} (F : RuleFamily Index State) : Prop :=
  ∀ i, F.legal i (F.root i)

theorem Capability.Reduction.rootLegal_ofAllLegalFamily {Index : Type u} {State : Type v} {F : RuleFamily Index State} (H : Capability.Reduction.AllLegalFamily F) : Capability.Reduction.FamilyRootLegal F :=
  H.rootLegal

abbrev Capability.Reduction.FamilyMoveClosed {Index : Type u} {State : Type v} (F : RuleFamily Index State) : Prop :=
  ∀ i s t, F.legal i s → F.step i t s → F.legal i t

theorem Capability.Reduction.closed_ofAllLegalFamily {Index : Type u} {State : Type v} {F : RuleFamily Index State} (H : Capability.Reduction.AllLegalFamily F) : Capability.Reduction.FamilyMoveClosed F :=
  H.closed

abbrev Capability.Reduction.FamilyAllStatesWF {Index : Type u} {State : Type v} (F : RuleFamily Index State) : Prop :=
  ∀ i, WellFounded (F.lt i)

theorem Capability.Reduction.wf_ofAllLegalFamily {Index : Type u} {State : Type v} {F : RuleFamily Index State} (H : Capability.Reduction.AllLegalFamily F) : Capability.Reduction.FamilyAllStatesWF F :=
  H.wf

abbrev Capability.Reduction.FamilyLaunchLegal {Proof : Type u} {State : Type v} (F : RuleFamily Nat State) (admitted : Proof → Prop) (width : Proof → Nat) (launch : Proof → State) : Prop :=
  ∀ p, admitted p → F.legal (width p) (launch p)

theorem Capability.Reduction.launchLegal_ofResourceReduction {Proof : Type u} {State : Type v} {F : RuleFamily Nat State} {admitted : Proof → Prop} {resource width : Proof → Nat} {bound : Nat → Nat} {launch : Proof → State} {sourceStep : Proof → State → State → Prop} (R : Capability.Reduction.ResourceReduction F admitted resource width bound launch sourceStep) : Capability.Reduction.FamilyLaunchLegal F admitted width launch :=
  R.launchLegal

abbrev Capability.Reduction.FamilyIncludesSourceSteps {Proof : Type u} {State : Type v} (F : RuleFamily Nat State) (admitted : Proof → Prop) (width : Proof → Nat) (sourceStep : Proof → State → State → Prop) : Prop :=
  ∀ p s t, admitted p → F.legal (width p) s → sourceStep p t s → F.step (width p) t s

theorem Capability.Reduction.steps_ofResourceReduction {Proof : Type u} {State : Type v} {F : RuleFamily Nat State} {admitted : Proof → Prop} {resource width : Proof → Nat} {bound : Nat → Nat} {launch : Proof → State} {sourceStep : Proof → State → State → Prop} (R : Capability.Reduction.ResourceReduction F admitted resource width bound launch sourceStep) : Capability.Reduction.FamilyIncludesSourceSteps F admitted width sourceStep :=
  R.includes

abbrev Capability.Reduction.RestrictionSameRoot {Index : Type u} {State : Type v} (large small : RuleFamily Index State) : Prop :=
  ∀ i, small.root i = large.root i

theorem Capability.Reduction.sameRoot_ofRestriction {Index : Type u} {State : Type v} {large small : RuleFamily Index State} (R : Capability.Reduction.StructuralRestriction large small) : Capability.Reduction.RestrictionSameRoot large small :=
  R.rootSame

abbrev Capability.Reduction.RestrictionLegalSubset {Index : Type u} {State : Type v} (large small : RuleFamily Index State) : Prop :=
  ∀ i s, small.legal i s → large.legal i s

theorem Capability.Reduction.legalSubset_ofRestriction {Index : Type u} {State : Type v} {large small : RuleFamily Index State} (R : Capability.Reduction.StructuralRestriction large small) : Capability.Reduction.RestrictionLegalSubset large small :=
  R.legalSubset

abbrev Capability.Reduction.RestrictionStepSubset {Index : Type u} {State : Type v} (large small : RuleFamily Index State) : Prop :=
  ∀ i s t, small.legal i s → small.legal i t → small.step i t s → large.step i t s

theorem Capability.Reduction.stepSubset_ofRestriction {Index : Type u} {State : Type v} {large small : RuleFamily Index State} (R : Capability.Reduction.StructuralRestriction large small) : Capability.Reduction.RestrictionStepSubset large small :=
  R.stepSubset

abbrev Capability.Reduction.DescentLegal {State : Type u} {Code : Type v}
    (valid : State → Prop) (O : Order Code) (quote : State → Code) :=
  ∀ s, valid s → O.legal (quote s)

abbrev Capability.Reduction.DescentStrict {State : Type u} {Code : Type v}
    (valid : State → Prop) (step : State → State → Prop) (O : Order Code)
    (quote : State → Code) :=
  ∀ s t, valid s → valid t → step t s → O.before (quote t) (quote s)

theorem Capability.Reduction.legal_ofDescentSpec {State : Type u} {Code : Type v}
    {valid : State → Prop} {step : State → State → Prop} {O : Order Code}
    (D : DescentSpec valid step O) : Capability.Reduction.DescentLegal valid O D.quote :=
  D.legal

theorem Capability.Reduction.strict_ofDescentSpec {State : Type u} {Code : Type v}
    {valid : State → Prop} {step : State → State → Prop} {O : Order Code}
    (D : DescentSpec valid step O) : Capability.Reduction.DescentStrict valid step O D.quote :=
  D.strict

theorem Capability.Reduction.compilation_ofSeparate {S : Signature} {T : Target S} {M : Machine S}
    (typing : Capability.Reduction.CompiledTyping T M) (entry : Capability.Reduction.CompiledEntry T M) : CompilationSpec T M :=
  ⟨fun p h => ⟨typing p h, entry p h⟩⟩

theorem Capability.Reduction.certificate_ofSeparate {S : Signature} {T : Target S} {M : Machine S}
    (initInv : Capability.Reduction.InitialInvariant T M) (initValid : Capability.Reduction.InitialValidity T M)
    (keepInv : Capability.Reduction.InvariantPreservation M) (keepValid : Capability.Reduction.ValidityPreservation M) :
    CertificateSpec T M :=
  ⟨fun p h => ⟨initInv p h, initValid p h⟩,
   fun p x l z h e => ⟨keepInv p x l z h e,keepValid p x l z h e⟩⟩

theorem Capability.Reduction.progress_ofSeparate {S : Signature} {T : Target S} {M : Machine S}
    (progress : Capability.Reduction.RuntimeProgress T M) (normal : Capability.Reduction.TerminalNormalization T M)
    (judgment : Capability.Reduction.TerminalJudgmentPreserved T M) (bad : Capability.Reduction.ContradictionCannotFinish T M) :
    ProgressSpec T M :=
  ⟨progress,fun p x q h f => ⟨normal p x q h f,judgment p x q h f⟩,bad⟩

theorem Capability.Reduction.correspondence_ofSeparate {S : Signature} {T : Target S} {M : Machine S}
    (actual : Capability.Reduction.RuntimeCorrespondence T M) (forward : Capability.Reduction.StepSimulationForward T M)
    (complete : Capability.Reduction.StepSimulationComplete T M) (waiting : Capability.Reduction.ReplyAtWaitingPort T M)
    (ownership : Capability.Reduction.ReplyOwnership T M) (legal : Capability.Reduction.ReplyLegality T M)
    (fresh : Capability.Reduction.ReplyFreshness T M) (consumed : Capability.Reduction.ReplyConsumption T M)
    (monotone : Capability.Reduction.ConsumptionMonotone T M) (everyReply : Capability.Reduction.EveryLegalReply T M) :
    CorrespondenceSpec T M :=
  ⟨actual,forward,complete,fun p x port n y h e =>
    ⟨waiting p x port n y h e,ownership p x port n y h e,legal p x port n y h e,
     fresh p x port n y h e,consumed p x port n y h e⟩,monotone,everyReply⟩

def Capability.Reduction.rank_ofSeparate {S : Signature} {M : Machine S} {Code : Type} {O : Order Code}
    (quote : S.State → Code) (legal : Capability.Reduction.QuoteLegality M O quote)
    (strict : Capability.Reduction.StrictMachineDescent M O quote) : RankSpec M O :=
  ⟨quote,legal,strict⟩

theorem Capability.Reduction.allLegal_ofSeparate {Index : Type u} {State : Type v} {F : RuleFamily Index State}
    (root : Capability.Reduction.FamilyRootLegal F) (closed : Capability.Reduction.FamilyMoveClosed F) (wf : Capability.Reduction.FamilyAllStatesWF F) :
    Capability.Reduction.AllLegalFamily F :=
  ⟨root,closed,wf⟩

/-- A genuinely selected edit at a currently owed source occurrence
leaves no residual instance of that obligation. The predicate
`unresolved before site after` describes the residual obligation in the
edited source, including any independently specified transport of sites.
This is an edit law, not a coverage/existence law. -/
abbrev Capability.Reduction.OwedSiteDischarge {S : Signature} (T : Target S) (M : Machine S)
    (selected : S.Source → S.State → S.Port → S.Source → S.Source → Prop)
    (unresolved : S.Source → S.Port → S.Source → Prop) : Prop :=
  ∀ p x port before after, M.invariant p x → T.owed (M.view x) port before →
    selected p x port before after → ¬ unresolved before port after

/-- A genuinely selected edit at a currently owed occurrence strictly
lowers the independently specified proof measure. The relation need not
be inferred well-founded from this law: any such claim needs separate
evidence about the supplied strict comparison. -/
abbrev Capability.Reduction.OwedEditMeasureDecrease {S : Signature} (T : Target S) (M : Machine S)
    (selected : S.Source → S.State → S.Port → S.Source → S.Source → Prop)
    {A : Type} (measure : S.Source → A) (strict : A → A → Prop) : Prop :=
  ∀ p x port before after, M.invariant p x → T.owed (M.view x) port before →
    selected p x port before after → strict (measure after) (measure before)

end OrdinalAnalysis
