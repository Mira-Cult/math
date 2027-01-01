import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalPoint
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model PALogic.Spec.PA.Signed BeeperPA.Ordinal.Coding.Model
open Aperture.PRA.LiteralDiagonal.StepDown (ReceiptInfo)
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

theorem numeralNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)
theorem tagCutShape (q j r:M)(h:rtag r=lit 6):ruleShape q j r↔
    signedValid (rprincipal r)∧cutRank (rprincipal r)≤ₚcutM q∧
    rbranch r=cond j (flipM (rprincipal r)) (rprincipal r) := by
  simp only [ruleShape,h,show (lit 6:M)≠Z from numeralNe 6 0 (by decide),numeralNe 6 7 (by decide),ite_false,ite_true]
theorem tagAccessShape (q j r:M)(h:rtag r=lit 7):ruleShape q j r := by
  simp only [ruleShape,h,show (lit 7:M)≠Z from numeralNe 7 0 (by decide),ite_false,ite_true]
theorem tagTerminalShape (q j r:M)(h:rtag r=Z):ruleShape q j r↔terminalGood q r := by
  simp only [ruleShape,h,ite_true]
theorem tagLogicalShape (q j r:M)(t0:rtag r≠Z)(t6:rtag r≠lit 6)(t7:rtag r≠lit 7):
    ruleShape q j r↔logicalShape q r∧
    (if rtag r=O then rbranch r=branchOf (rprincipal r) j
     else if rtag r=lit 2 then rbranch r=viewLeft (rprincipal r) Z∨rbranch r=viewRight (rprincipal r) Z
     else if rtag r=lit 3 then rwitness r=j∧rbranch r=viewLeft (rprincipal r) j
     else if rtag r=lit 4 then rbranch r=cond j (memLit (rwitness r)) (viewLeft (rprincipal r) (rwitness r))
     else if rtag r=lit 5 then rbranch r=viewLeft (rprincipal r) Z
     else False) := by
  simp only [ruleShape,t0,t6,t7,ite_false,memLit]
theorem localLogical (q j r:M)(h:ruleShape q j r)(t0:rtag r≠Z)(t6:rtag r≠lit 6)(t7:rtag r≠lit 7):logicalShape q r :=
  ((tagLogicalShape _ _ _ t0 t6 t7).mp h).1

theorem extrasAccess (r w c:M)(h:rtag r=lit 7):withExtras (ruleExtras r) w c↔subSeq c w := by
  unfold withExtras ruleExtras
  rw [ite_eq_left h,appendZero]
theorem extrasOrdinary (r w c:M)(h7:rtag r≠lit 7)(h3:rtag r≠lit 3):
    withExtras (ruleExtras r) w c↔unaryIntro (rbranch r) w c := by
  unfold withExtras ruleExtras unaryIntro
  rw [ite_eq_right h7,ite_eq_right h3,appendCons,appendZero]
theorem extrasUniversal (r w c:M)(h:rtag r=lit 3):
    withExtras (ruleExtras r) w c↔subSeq c (consN (absLit (rwitness r)) (consN (rbranch r) w)) := by
  unfold withExtras ruleExtras
  rw [ite_eq_right (by rw [h];exact numeralNe 3 7 (by decide)),ite_eq_left h,appendCons,appendCons,appendZero]

theorem debtOrdinary (r n:M)(h:rtag r≠lit 4):debt r n=appendM (ordM n) (consN Z Z) := by
  unfold debt;rw [ite_eq_right h]
theorem debtExist (r n:M)(h:rtag r=lit 4):debt r n=appendM (appendM (ordM n) (consN Z Z)) (consN Z Z) := by
  unfold debt;rw [ite_eq_left h]

theorem capMaxLeft (cap:PR 1)(q j:M):coreCap cap q≤ₚcapMax cap q j:=((normMaxLe _ _ _).mp (leR _)).1
theorem capMaxRight (cap:PR 1)(q j:M):j≤ₚcapMax cap q j:=((normMaxLe _ _ _).mp (leR _)).2
theorem capPositive (cap:PR 1)(q:M):O≤ₚcoreCap cap q:=leTrans (resourcePositive _) (coreCapEnd _ _)
theorem capMaxMono (cap:PR 1)(q j q' j':M)(hq:coreCap cap q≤ₚcoreCap cap q')(hj:j≤ₚcapMax cap q' j'):
    capMax cap q j≤ₚcapMax cap q' j' :=
  (normMaxLe _ _ _).mpr ⟨leTrans hq (capMaxLeft _ _ _),hj⟩
theorem receiptBoundMono (cap:PR 1)(q j q' j':M)(h:capMax cap q j≤ₚcapMax cap q' j'):
    receiptBound cap q j≤ₚreceiptBound cap q' j' :=power3Mono _ _ (leSucc h)
theorem baseBelowReceipt (cap:PR 1)(q j:M):coreCap cap q≤ₚreceiptBound cap q j :=
  leTrans (capMaxLeft _ _ _) (indexBelowPower _)
theorem receiptAtLeastTwo (cap:PR 1)(q j:M):lit 2≤ₚreceiptBound cap q j :=
  leTrans (leSucc (leSucc (leZ _))) (power3Growth _)
theorem promoteReceipt {s t b k k':M}(h:ReceiptInfo s t b k)(le:k≤ₚk'):ReceiptInfo s t b k' :=
  ⟨h.1,h.2.1,h.2.2.1,leTrans h.2.2.2 le⟩

structure GrowLaw (grow:PR 1):Prop where
  inflationary:∀ a:M,a≤ₚat1 grow a
  monotone:∀ a b:M,a≤ₚb → at1 grow a≤ₚat1 grow b

theorem growCap (grow:PR 1)(h:GrowLaw (M:=M) grow)(cap:PR 1)(q j:M):
    coreCap cap q≤ₚat1 grow (capMax cap q j):=leTrans (capMaxLeft _ _ _) (h.inflationary _)

theorem capAfterFloor (cap grow:PR 1)(gg:GrowLaw (M:=M) grow)(q j r:M):
    capMax cap q j≤ₚcapAfter cap grow q j r := by
  unfold capAfter
  split
  · exact leR _
  · exact gg.inflationary _
theorem capAfterCeil (cap grow:PR 1)(gg:GrowLaw (M:=M) grow)(q j r:M):
    capAfter cap grow q j r≤ₚat1 grow (capMax cap q j) := by
  unfold capAfter
  split
  · exact gg.inflationary _
  · exact leR _
theorem capAfterMono (cap grow:PR 1)(gg:GrowLaw (M:=M) grow)(q j r q' j':M)
    (h:capMax cap q j≤ₚcapMax cap q' j'):
    capAfter cap grow q j r≤ₚcapAfter cap grow q' j' r := by
  unfold capAfter
  by_cases t:rtag r=lit 3
  · rw [ite_eq_left t,ite_eq_left t];exact h
  · rw [ite_eq_right t,ite_eq_right t];exact gg.monotone _ _ h

theorem receiptBoundAtLeft (cap grow:PR 1)(q j r:M):
    receiptBound cap q j≤ₚreceiptBoundAt cap grow q j r:=((normMaxLe _ _ _).mp (leR _)).1
theorem receiptBoundAtRight (cap grow:PR 1)(q j r:M):
    capAfter cap grow q j r≤ₚreceiptBoundAt cap grow q j r:=((normMaxLe _ _ _).mp (leR _)).2

theorem receiptBoundAtUniversal (cap grow:PR 1)(q j r:M)(tag:rtag r=lit 3):
    receiptBoundAt cap grow q j r=receiptBound cap q j := by
  unfold receiptBoundAt capAfter
  rw [ite_eq_left tag]
  unfold normMax
  apply ite_eq_right
  intro h
  exact notLT _ (leTrans h (indexBelowPower (capMax cap q j)))

theorem capAfterMonoTag (cap grow:PR 1)(gg:GrowLaw (M:=M) grow)(q j r q' j' r':M)
    (h:capMax cap q j≤ₚcapMax cap q' j') (tag:rtag r'=lit 3 → rtag r=lit 3):
    capAfter cap grow q j r≤ₚcapAfter cap grow q' j' r' := by
  by_cases t:rtag r'=lit 3
  · unfold capAfter
    rw [ite_eq_left (tag t),ite_eq_left t]
    exact h
  · have cb:=leTrans (capAfterCeil cap grow gg q j r) (gg.monotone _ _ h)
    -- Explicitly expose the target branch, keeping the source cap folded.
    have e:capAfter cap grow q' j' r'=at1 grow (capMax cap q' j'):=by unfold capAfter;rw [ite_eq_right t]
    rw [e]
    exact cb

theorem receiptBoundAtMono (cap grow:PR 1)(gg:GrowLaw (M:=M) grow)(q j r q' j' r':M)
    (h:capMax cap q j≤ₚcapMax cap q' j') (tag:rtag r'=lit 3 → rtag r=lit 3):
    receiptBoundAt cap grow q j r≤ₚreceiptBoundAt cap grow q' j' r' :=
  (normMaxLe _ _ _).mpr ⟨leTrans (receiptBoundMono cap q j q' j' h) (receiptBoundAtLeft _ _ _ _ _),
    leTrans (capAfterMonoTag cap grow gg q j r q' j' r' h tag) (receiptBoundAtRight _ _ _ _ _)⟩
theorem receiptBoundAtTwo (cap grow:PR 1)(q j r:M):lit 2≤ₚreceiptBoundAt cap grow q j r :=
  leTrans (receiptAtLeastTwo _ _ _) (receiptBoundAtLeft _ _ _ _ _)

theorem accBitLe (leaf:PR 1)(p:M)(h:properCore leaf p):accM p≤ₚO := by
  rcases (properCoreFields _ _ h).2.2 with z|o
  · rw [z];exact leZ _
  · rw [o];exact leR _

theorem localMk (leaf cap grow:PR 1)(q j r n s r0 n0 s0:M)
    (sh:ruleShape q j r)(st:stableRule r r0)(re:resourceRule cap q r)
    (h:rtag r≠Z → nonterminal leaf cap grow q j (resultM r n s) (resultM r0 n0 s0)):
    localPoint leaf cap grow q j (resultM r n s) (resultM r0 n0 s0) := by
  unfold localPoint
  rw [(resultFields _ _ _).1,(resultFields _ _ _).1]
  exact ⟨sh,st,re,h⟩

theorem stableRefl (r:M):stableRule r r:=⟨rfl,fun _ _=>rfl,fun _=>rfl,fun _=>rfl⟩
theorem terminalTransport (q q' r:M)(h:terminalGood q r)
    (tr:∀ a, member a (endM q) → literalTruth a → member a (endM q')):
    terminalGood q' r := by
  rcases h with ⟨m,t⟩|⟨m,t⟩
  · exact .inl ⟨tr _ m t,t⟩
  · exact .inr ⟨tr _ m t,t⟩
theorem truthNoLogical (a i:M)(h:literalTruth a):viewTag a i=Z := by
  rcases (literalTruthRead a).mp h with h|⟨sg,_,ha,_⟩
  · rw [viewTagRead,h,ite_eq_right (fun e=>notLT _ e)]
  · rw [viewTagRead,ite_eq_left sg]
    rcases ha with z|o
    · rw [z,ite_eq_right (show (Z:M)≠lit 3 from numeralNe 0 3 (by decide)),ite_eq_right (show (Z:M)≠lit 4 from numeralNe 0 4 (by decide)),
      ite_eq_right (show (Z:M)≠lit 5 from numeralNe 0 5 (by decide))]
    · rw [o,ite_eq_right (show (O:M)≠lit 3 from numeralNe 1 3 (by decide)),ite_eq_right (show (O:M)≠lit 4 from numeralNe 1 4 (by decide)),
      ite_eq_right (show (O:M)≠lit 5 from numeralNe 1 5 (by decide))]
#print axioms truthNoLogical
#print axioms localMk
end PALogic.Spec.PA.Signed.Preproof
