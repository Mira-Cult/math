import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceInductionPrefix
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalTransport
import OrdinalAnalysisAdaptersPAClockReflection436.ResourceBranch
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceBaseDispatch
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceArithmeticLocal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Induction PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.Signed.MacroPrefix
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem neL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)

/-- The selected disjunct is explicit; the rule is independent of the
query index. The source sequence retains the original principal. -/
theorem prefixDisjData (p i:M)(hp:VProof (MP.proofM (ProperPrefix.frame p)) (MP.formM (ProperPrefix.frame p)))
    (ht:F (G (MP.proofM (ProperPrefix.frame p)))=lit 18)
    (hs:ProperPrefix.stage p=Z∨ProperPrefix.stage p=lit 1∨ProperPrefix.stage p=lit 2∨ProperPrefix.stage p=lit 3):
    ∃ A B C w b:M, (b=B∨b=C)∧signedValid A∧member A (ProperPrefix.endM p)∧
      (∀ j:M, principalM A j=pv 2 B C)∧
      (∀ j:M,ProperPrefix.ruleM p j=ruleViewM (lit 2) A w b)∧
      F b≠lit 3∧ProperPrefix.endM (ProperPrefix.nextPrefix p)=consN b (ProperPrefix.endM p):=by
  let s:=ProperPrefix.frame p
  have ep:ProperPrefix.mkM (ProperPrefix.stage p) s=p:=decodePair _
  have val:=inductionPrefixValid s hp ht
  let A:=ProperPrefix.outer s
  let B:=baseLit (ProperPrefix.x s) (ProperPrefix.a s)
  let C:=ProperPrefix.inner s
  let D:=stepLit (ProperPrefix.x s) (ProperPrefix.a s)
  let E:=ProperPrefix.universal s
  rcases hs with h|h|h|h
  · have e:ProperPrefix.mkM Z s=p:=by rw [←h];exact ep
    have l:=ProperPrefix.local0 s i hp ht
    dsimp only at l
    rw [e] at l
    refine ⟨A,B,C,Z,B,.inl rfl,val.1,l.2.1,?_,?_,?_,l.2.2.2⟩
    · intro j;exact (ProperPrefix.local0 s j hp ht).2.2.1
    · intro j;rw [←e];exact (ProperPrefix.local0 s j hp ht).1
    · change F (rawNeg _ )≠lit 3;rw [rawNeg,fstPair];exact neL 1 3 (by decide)
  · have e:ProperPrefix.mkM (lit 1) s=p:=by rw [←h];exact ep
    have l:=ProperPrefix.local1 s i hp ht
    dsimp only at l;rw [e] at l
    refine ⟨A,B,C,O,C,.inr rfl,val.1,l.2.1,?_,?_,?_,l.2.2.2⟩
    · intro j;exact (ProperPrefix.local1 s j hp ht).2.2.1
    · intro j;rw [←e];exact (ProperPrefix.local1 s j hp ht).1
    · change F (rawPos _)≠lit 3;rw [rawPos,fstPair];exact neL 0 3 (by decide)
  · have e:ProperPrefix.mkM (lit 2) s=p:=by rw [←h];exact ep
    have l:=ProperPrefix.local2 s i
    dsimp only at l;rw [e] at l
    refine ⟨C,D,E,Z,D,.inl rfl,val.2.1,l.2.1,?_,?_,?_,l.2.2.2⟩
    · intro j;exact (ProperPrefix.local2 s j).2.2.1
    · intro j;rw [←e];exact (ProperPrefix.local2 s j).1
    · change F (rawNeg _)≠lit 3;rw [rawNeg,fstPair];exact neL 1 3 (by decide)
  · have e:ProperPrefix.mkM (lit 3) s=p:=by rw [←h];exact ep
    have l:=ProperPrefix.local3 s i
    dsimp only at l;rw [e] at l
    refine ⟨C,D,E,O,E,.inr rfl,val.2.1,l.2.1,?_,?_,?_,l.2.2.2⟩
    · intro j;exact (ProperPrefix.local3 s j).2.2.1
    · intro j;rw [←e];exact (ProperPrefix.local3 s j).1
    · change F (rawPos _)≠lit 3;rw [rawPos,fstPair];exact neL 0 3 (by decide)

theorem prefixDisjShape (q j A B C w b:M)(ha:signedValid A)(hm:member A (endM q))
    (hp:principalM A Z=pv 2 B C)(hb:b=B∨b=C):ruleShape q j (ruleViewM (lit 2) A w b):=by
  have f:=ruleViewFields (lit 2:M) A w b
  unfold ruleShape logicalShape
  dsimp only
  rw [f.1,f.2.1,f.2.2.1,f.2.2.2]
  simp only [show (lit 2:M)≠Z from Equations.nz _,neL 2 7 (by decide),neL 2 6 (by decide),show (lit 2:M)≠O from neL 2 1 (by decide),ite_false,ite_true]
  rw [viewTag,viewLeft,viewRight,hp]
  simp only [pv,fstPair,sndPair]
  exact ⟨⟨ha,hm,True.intro⟩,hb⟩

/-- A single actual proper unary prefix step. The literal code-level
rank payment and resource cap are supplied by its concrete source case. -/
theorem prefixDisjPoint (grow:PR 1)(gg:GrowLaw (M:=M) grow)(q j p n receipt:M)
    (hp:VProof (MP.proofM (ProperPrefix.frame p)) (MP.formM (ProperPrefix.frame p)))
    (ht:F (G (MP.proofM (ProperPrefix.frame p)))=lit 18)
    (hs:ProperPrefix.stage p=Z∨ProperPrefix.stage p=lit 1∨ProperPrefix.stage p=lit 2∨ProperPrefix.stage p=lit 3)
    (hq:endM q=ProperPrefix.endM p)(hn:endM n=ProperPrefix.endM (ProperPrefix.nextPrefix p))
    (hc:properCore leafCheckPR n)(cut:cutM n≤ₚcutM q)(acc:accM n≤ₚaccM q)
    (pay:ReceiptInfo receipt (ordM q) (appendM (ordM n) (consN Z Z)) (receiptBound leafCapPR q j))
    (cap:coreCap leafCapPR n≤ₚcoreCap leafCapPR q):
    localPoint leafCheckPR leafCapPR grow q j (resultM (ProperPrefix.ruleM p j) n receipt)
      (resultM (ProperPrefix.ruleM p Z) n receipt):=by
  obtain ⟨A,B,C,w,b,hb,ha,hm,hp',hr,hb3,he⟩:=prefixDisjData p j hp ht hs
  rw [hr j,hr Z]
  let r:=ruleViewM (lit 2:M) A w b
  have t:rtag r=lit 2:=(ruleViewFields _ _ _ _).1
  apply (pointView _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨prefixDisjShape q j A B C w b ha (hq.symm ▸ hm) (hp' Z) hb,stableRefl _,?_,?_⟩
  · unfold resourceRule;rw [t];exact ⟨fun e=>False.elim (neL 2 4 (by decide) e),fun e=>False.elim (neL 2 6 (by decide) e)⟩
  · intro _
    refine ⟨hc,cut,acc,?_,?_,?_,fun _=>rfl⟩
    · apply (extrasOrdinary _ _ _ (by rw [t];exact neL 2 7 (by decide)) (by rw [t];exact neL 2 3 (by decide))).mpr
      unfold unaryIntro;rw [(ruleViewFields (lit 2:M) A w b).2.2.2,hn,hq,he];exact fun _ h=>h
    · rw [debtOrdinary _ _ (by rw [t];exact neL 2 4 (by decide))]
      exact promoteReceipt pay (receiptBoundAtLeft _ _ _ _ _)
    · exact leTrans cap (leTrans (capMaxLeft _ _ _) (capAfterFloor _ _ gg _ _ _))
#print axioms prefixDisjPoint

theorem crossBudgetRoom (d:M):d≤ₚcrossBudget d∧triple (lit 4:M)≤ₚcrossBudget d:=by
  have ax:∀ u v:M,u≤ₚu⊕ₚv:=fun u v=>by
    have h:=leAddLeft u (leZ v);rw [addZ] at h;exact h
  have a:(O:M)≤ₚS d:=leSucc (leZ d)
  have two:lit 2≤ₚS d⊕ₚS d:=by
    have h:=leTrans (leAddRight a O) (leAddLeft (S d) a)
    have z:(O:M)⊕ₚO=lit 2:=by change S Z⊕ₚS Z=lit 2;rw [addS,addZ];rfl
    rw [z] at h;exact h
  have sb:lit 4≤ₚsyntaxBudget d:=leSucc (leSucc (leTrans two (ax _ _)))
  have base:d≤ₚsyntaxBudget d:=leTrans (leStep _) (leTrans (ax _ _) (leTrans (ax _ _) (leTrans (leStep _) (leStep _))))
  unfold crossBudget
  refine ⟨leTrans base (leTrans (ax _ _) (leTrans (ax _ _) (leStep _))),leTrans (tripleMono sb) (leStep _)⟩
private theorem prefixCapOrdinary (p d N:M)(hp:VProof (MP.proofM (ProperPrefix.frame p)) (MP.formM (ProperPrefix.frame p)))
    (ht:F (G (MP.proofM (ProperPrefix.frame p)))=lit 18)
    (hs:ProperPrefix.stage p=Z∨ProperPrefix.stage p=lit 1∨ProperPrefix.stage p=lit 2∨ProperPrefix.stage p=lit 3)
    (h:MacroPrefix.crossBudget d≤ₚN∧crossBudget d≤ₚN∧resourceBound (ProperPrefix.endM p)≤ₚN∧SourceLeaf.envMax (MP.envM (ProperPrefix.frame p))≤ₚN):
    coreCap leafCapPR (UnifiedSource.leafM (lit 3) (ProperPrefix.nextPrefix p) d)≤ₚN:=by
  obtain ⟨A,B,C,w,b,hb,ha,hm,hp',hr,hb3,he⟩:=prefixDisjData p Z hp ht hs
  apply (prefixCapBound _ _ _).mpr
  refine ⟨h.1,h.2.1,?_,?_⟩
  · rw [he,resourceCons,ite_eq_right hb3];exact h.2.2.1
  · rw [ProperPrefix.nextPrefixExact,ProperPrefix.frameRead];exact h.2.2.2

/-- Original accepted induction frame introduces precisely the first
disjunct and pays the actual strict cross-omega receipt. -/
theorem inductionFrameLocalPoint (grow:PR 1)(gg:GrowLaw (M:=M) grow)(s i d:M)
    (h:UnifiedSource.Guard0 s d)(tag:F (G (MP.proofM s))=lit 18):
    let p:=ProperPrefix.mkM Z s
    let q:=UnifiedSource.leafM Z s d
    let n:=UnifiedSource.leafM (lit 3) (ProperPrefix.mkM O s) d
    localPoint leafCheckPR leafCapPR grow q i (resultM (ProperPrefix.ruleM p i) n (ProperPrefix.rootReceipt s))
      (resultM (ProperPrefix.ruleM p Z) n (ProperPrefix.rootReceipt s)):=by
  dsimp only
  let p:=ProperPrefix.mkM Z s
  let q:=UnifiedSource.leafM Z s d
  let n:=UnifiedSource.leafM (lit 3) (ProperPrefix.mkM O s) d
  have pb:=(frame0CapBound s d _).mp (leR (coreCap leafCapPR q))
  have pay:triple (lit 4:M)≤ₚreceiptBound leafCapPR q i:=leTrans (crossBudgetRoom d).2 (leTrans pb.2.1 (baseBelowReceipt _ _ _))
  have child:=UnifiedSource.prefixInitialChild s d _ h tag pay
  have ep:ProperPrefix.nextPrefix p=ProperPrefix.mkM O s:=by rw [ProperPrefix.nextPrefixExact,ProperPrefix.stageRead,ProperPrefix.frameRead];rfl
  have fp:=frameFields s d
  have fn:=prefixFields (ProperPrefix.mkM O s) d
  have cc:coreCap leafCapPR n≤ₚcoreCap leafCapPR q:=by
    unfold n;rw [←ep]
    apply prefixCapOrdinary p d _
    · rw [ProperPrefix.frameRead];exact h.1
    · rw [ProperPrefix.frameRead];exact tag
    · exact .inl (ProperPrefix.stageRead _ _)
    · rw [ProperPrefix.endAt0,ProperPrefix.frameRead];exact pb
  apply prefixDisjPoint grow gg q i p n _
  · rw [ProperPrefix.frameRead];exact h.1
  · rw [ProperPrefix.frameRead];exact tag
  · exact .inl (ProperPrefix.stageRead _ _)
  · rw [ProperPrefix.endAt0];exact fp.1
  · rw [ep];exact fn.1
  · exact oldCore _ child.1
  · rw [fn.2.1,fp.2.1];exact leR _
  · rw [fn.2.2,fp.2.2];exact leR _
  · exact child.2
  · exact cc

theorem inductionPrefixOrdinaryPoint (grow:PR 1)(gg:GrowLaw (M:=M) grow)(p i d:M)(h:UnifiedSource.Guard3 p d)
    (hs:ProperPrefix.stage p=lit 1∨ProperPrefix.stage p=lit 2∨ProperPrefix.stage p=lit 3):
    let q:=UnifiedSource.leafM (lit 3) p d
    let n:=UnifiedSource.leafM (lit 3) (ProperPrefix.nextPrefix p) d
    localPoint leafCheckPR leafCapPR grow q i (resultM (ProperPrefix.ruleM p i) n (ProperPrefix.prefixReceipt p))
      (resultM (ProperPrefix.ruleM p Z) n (ProperPrefix.prefixReceipt p)):=by
  dsimp only
  let q:=UnifiedSource.leafM (lit 3) p d
  let n:=UnifiedSource.leafM (lit 3) (ProperPrefix.nextPrefix p) d
  have fp:=prefixFields p d
  have fn:=prefixFields (ProperPrefix.nextPrefix p) d
  have child:=UnifiedSource.prefixNextChild p d (receiptBound leafCapPR q i) h hs
  have cb:coreCap leafCapPR n≤ₚcoreCap leafCapPR q:=prefixCapOrdinary p d _ h.1 h.2.2.1 (.inr hs) ((prefixCapBound _ _ _).mp (leR _))
  exact prefixDisjPoint grow gg q i p n _ h.1 h.2.2.1 (.inr hs) fp.1 fn.1 (oldCore _ child.1)
    (by rw [fp.2.1,fn.2.1];exact leR _) (by rw [fp.2.2,fn.2.2];exact leR _) child.2 cb
#print axioms inductionFrameLocalPoint
#print axioms inductionPrefixOrdinaryPoint

private theorem tailLinear (d i:M):
    triple (S (S (S (S ((S d⊕ₚS d)⊕ₚi))))⊕ₚtriple i)=
    timesM (lit 3) ((lit 4⊕ₚtimesM (lit 2) (S d))⊕ₚtimesM (lit 4) i):=by
  have two (a:M):timesM (lit 2) a=a⊕ₚa:=by
    rw [mulMComm]
    change timesM a (S (S Z))=_
    rw [timesMSuccRight,timesMSuccRight,timesMZeroRight,addZero]
  have e:timesM (lit 4) i=i⊕ₚtriple i:=by
    rw [mulMComm]
    change timesM i (S (S (S (S Z))))=_
    repeat rw [timesMSuccRight]
    rw [timesMZeroRight,addZero]
    unfold triple
    simp only [addAssoc]
  have t(a:M):timesM (lit 3) a=triple a:=by
    rw [mulMComm]
    change timesM a (S (S (S Z)))=_
    repeat rw [timesMSuccRight]
    rw [timesMZeroRight,addZero];rfl
  rw [two,e,t]
  congr 1
  simp only [addAssoc]
  have l (a:M):lit 4⊕ₚa=S (S (S (S a))) :=by
    change S (S (S (S Z)))⊕ₚa=_
    simp only [addSucc,addZero]
  rw [l]
  simp only [addSucc,addAssoc]

theorem inductionUniversalPoint (grow:PR 1)(gg:GrowLaw (M:=M) grow)(p i d:M)(h:UnifiedSource.Guard3 p d)
    (hs:ProperPrefix.stage p=lit 4):
    let q:=UnifiedSource.leafM (lit 3) p d
    let n:=UnifiedSource.leafM (lit 4) (ProperPrefix.nextLoop p i) d
    let n0:=UnifiedSource.leafM (lit 4) (ProperPrefix.nextLoop p Z) d
    localPoint leafCheckPR leafCapPR grow q i (resultM (ProperPrefix.ruleM p i) n (ProperPrefix.universalReceipt p i))
      (resultM (ProperPrefix.ruleM p Z) n0 (ProperPrefix.universalReceipt p Z)):=by
  dsimp only
  let s:=ProperPrefix.frame p
  let q:=UnifiedSource.leafM (lit 3) p d
  let n:=UnifiedSource.leafM (lit 4) (ProperPrefix.nextLoop p i) d
  let r:=ProperPrefix.ruleM p i
  let A:=ProperPrefix.universal s
  let B:=rawPos (instRaw (ProperPrefix.x s) (ProperPrefix.a s) i)
  have e:ProperPrefix.mkM (lit 4) s=p:=by rw [←hs];exact decodePair _
  have l:=ProperPrefix.local4 s i
  dsimp only at l;rw [e] at l
  have l0:=ProperPrefix.local4 s Z
  dsimp only at l0;rw [e] at l0
  have f:=prefixFields p d
  have fn:=loopFields (ProperPrefix.nextLoop p i) d
  have tag:rtag r=lit 3:=by unfold r;rw [l.1];exact (ruleViewFields (lit 3:M) _ _ _).1
  have vv:∀ j:M,principalM A j=pv 3 (rawPos (instRaw (ProperPrefix.x s) (ProperPrefix.a s) j)) Z:=fun j=> (ProperPrefix.local4 s j).2.2.1
  have rv:ruleShape q i r:=by
    unfold r;rw [l.1]
    change ruleShape q i (ruleViewM (lit 3) A i B)
    have rr:=ruleViewFields (lit 3:M) A i B
    unfold ruleShape logicalShape
    dsimp only
    rw [rr.1,rr.2.1,rr.2.2.1,rr.2.2.2]
    simp only [show (lit 3:M)≠Z from Equations.nz _,neL 3 7 (by decide),neL 3 6 (by decide),show (lit 3:M)≠O from neL 3 1 (by decide),neL 3 2 (by decide),ite_false,ite_true]
    rw [viewTag,viewLeft,vv Z,vv i]
    simp only [pv,fstPair,sndPair]
    exact ⟨⟨(inductionPrefixValid s h.1 h.2.2.1).2.2,f.1.symm ▸ l.2.1,by trivial⟩,by trivial,by trivial⟩
  apply (pointView _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨rv,?_,?_,?_⟩
  · rw [l.1,l0.1]
    unfold stableRule NormalizedIdentity.viewM rtag rprincipal rwitness rbranch
    simp only [fstPair,sndPair,neL 3 4 (by decide),neL 3 2 (by decide),neL 3 5 (by decide),false_or,false_implies,true_and]
    exact ⟨fun _ _=>True.intro,True.intro⟩
  · unfold resourceRule;rw [tag];exact ⟨fun z=>False.elim (neL 3 4 (by decide) z),fun z=>False.elim (neL 3 6 (by decide) z)⟩
  · intro _
    have cp:coreCap leafCapPR q≤ₚcapMax leafCapPR q i:=capMaxLeft _ _ _
    have ci:i≤ₚcapMax leafCapPR q i:=capMaxRight _ _ _
    have pb:=(prefixCapBound p d _).mp cp
    have bd:=crossBudgetRoom d
    have m4:lit 4≤ₚcapMax leafCapPR q i:=leTrans (by unfold triple;exact leTrans (leParts _ _) (leParts _ _)) (leTrans bd.2 pb.2.1)
    have pay:triple (ResourceRank.count (ProperPrefix.nextLoop p i))≤ₚreceiptBound leafCapPR q i:=by
      apply leTrans (ProperPrefix.loopTailBound p i d h.1 h.2.2.1 h.2.1)
      rw [tailLinear]
      exact inductionLinearReserve _ _ _ (leTrans bd.1 pb.2.1) ci m4
    have child:=UnifiedSource.loopInitialChild p i d _ h hs pay
    have seq:subSeq (Induction.endM (ProperPrefix.nextLoop p i)) (consN (pairN (lit 3) i) (consN B (ProperPrefix.endM p))) :=by
      rw [l.2.2.2]
      intro z hz
      rw [memberCons,memberCons] at hz ⊢
      rcases hz with zB|zA|old
      · exact .inr (.inl zB)
      · exact .inl zA
      · exact .inr (.inr old)
    have cc:coreCap leafCapPR n≤ₚcapMax leafCapPR q i:=by
      apply (loopCapBound _ _ _).mpr
      refine ⟨pb.1,pb.2.1,?_,?_⟩
      · exact leTrans (resourceUniversalBranch B i _ _ (by unfold B rawPos;rw [fstPair];exact neL 0 3 (by decide)) seq) ((normMaxLe _ _ _).mpr ⟨ci,pb.2.2.1⟩)
      · rw [ProperPrefix.nextLoopExact,(Induction.nodeFields _ _ _ _ _).2.2.2.1];exact ci
    refine ⟨oldCore _ child.1,?_,?_,?_,?_,?_,fun z=>False.elim (z tag)⟩
    · rw [f.2.1,fn.2.1];exact leR _
    · rw [f.2.2,fn.2.2];exact leR _
    · apply (extrasUniversal _ _ _ tag).mpr
      rw [fn.1,f.1]
      unfold r;rw [l.1]
      change subSeq (Induction.endM (ProperPrefix.nextLoop p i)) (consN (absLit (rwitness (ruleViewM (lit 3) A i B))) (consN (rbranch (ruleViewM (lit 3) A i B)) (ProperPrefix.endM p)))
      rw [(ruleViewFields (lit 3:M) A i B).2.2.1,(ruleViewFields (lit 3:M) A i B).2.2.2]
      exact seq
    · rw [debtOrdinary _ _ (by rw [tag];exact neL 3 4 (by decide))]
      exact promoteReceipt child.2 (receiptBoundAtLeft _ _ _ _ _)
    · exact leTrans cc (capAfterFloor _ _ gg _ _ _)
#print axioms inductionUniversalPoint


theorem inductionFrameResult (s i d:M)(tg:F (G (MP.proofM s))=lit 18):
    let p:=UnifiedSource.leafM Z s d
    at2 rulePR p i=ProperPrefix.ruleM (ProperPrefix.mkM Z s) i∧
    at2 predPR p i=UnifiedSource.leafM (lit 3) (ProperPrefix.mkM O s) d∧
    at2 receiptPR p i=ProperPrefix.rootReceipt s:=by
  dsimp only
  let p:=UnifiedSource.leafM Z s d
  obtain ⟨_,_,_,_,_,ht,hs,hd⟩:=UnifiedSource.fields Z s d
  have eqS:eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0))=s:=by rw [oneE,Equations.proj];exact hs
  have eqD:eval (one auxP (.proj 0)) (push p (push i Fin.elim0))=d:=by rw [oneE,Equations.proj];exact hd
  have eqT:eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))=Z:=by rw [oneE,Equations.proj];exact ht
  have old:F (G (MP.proofM (eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0)))))=Z∨F (G (MP.proofM (eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0)))))=O∨F (G (MP.proofM (eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0)))))=lit 18:=by
    rw [eqS,tg];exact .inr (.inr rfl)
  refine ⟨?_,?_,?_⟩
  · unfold rulePR at2;rw [chooseE,eqT,condZ,frameRuleOld _ _ _ old]
    unfold UnifiedSource.frameRule
    rw [UnifiedSource.switchRead,sourceTagRead,eqS,tg]
    simp only [List.find?,neL 18 0 (by decide),neL 18 1 (by decide),decide_false,decide_true,Bool.false_eq_true,twoE,Equations.proj]
    unfold ProperPrefix.mk
    rw [pairE,Equations.zero,eqS]
    rfl
  · unfold predPR at2;rw [chooseE,eqT,condZ,framePredOld _ _ _ _ old]
    unfold UnifiedSource.framePred
    rw [UnifiedSource.switchRead,sourceTagRead,eqS,tg]
    simp only [List.find?,neL 18 0 (by decide),neL 18 1 (by decide),decide_false,decide_true,Bool.false_eq_true]
    rw [UnifiedSource.leafNodeRead,constE,eqD,←UnifiedSource.leafRead]
    unfold ProperPrefix.mk
    rw [pairE,constE,eqS];rfl
  · unfold receiptPR at2;rw [chooseE,eqT,condZ,frameReceiptOld _ _ _ _ old]
    unfold UnifiedSource.frameReceipt
    rw [UnifiedSource.switchRead,sourceTagRead,eqS,tg]
    simp only [List.find?,neL 18 0 (by decide),neL 18 1 (by decide),decide_false,decide_true,Bool.false_eq_true,oneE,eqS]
    rfl

theorem inductionPrefixResult (s i d:M):
    let p:=UnifiedSource.leafM (lit 3) s d
    at2 rulePR p i=ProperPrefix.ruleM s i∧
    at2 predPR p i=(if ProperPrefix.stage s=lit 4 then UnifiedSource.leafM (lit 4) (ProperPrefix.nextLoop s i) d else UnifiedSource.leafM (lit 3) (ProperPrefix.nextPrefix s) d)∧
    at2 receiptPR p i=(if ProperPrefix.stage s=lit 4 then ProperPrefix.universalReceipt s i else ProperPrefix.prefixReceipt s):=by
  dsimp only
  let p:=UnifiedSource.leafM (lit 3) s d
  obtain ⟨_,_,_,_,_,ht,hs,hd⟩:=UnifiedSource.fields (lit 3:M) s d
  have eqS:eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0))=s:=by rw [oneE,Equations.proj];exact hs
  have eqD:eval (one auxP (.proj 0)) (push p (push i Fin.elim0))=d:=by rw [oneE,Equations.proj];exact hd
  have eqT:eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))=lit 3:=by rw [oneE,Equations.proj];exact ht
  have oth:∀ m:SourceMacro,eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))≠lit (macroIndex m):=by
    rw [eqT];intro m;cases m <;> exact neL _ _ (by decide)
  have nz:eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))≠Z:=by rw [eqT];exact Equations.nz _
  refine ⟨?_,?_,?_⟩
  · unfold rulePR at2
    rw [chooseE,condNZ nz,macroChoiceOther _ _ _ _ oth,eqIfE',constE,eqT,ite_eq_right (neL 3 10 (by decide))]
    unfold UnifiedSource.rulePR
    rw [UnifiedSource.switchRead,eqT]
    simp only [List.find?,neL 3 0 (by decide),neL 3 1 (by decide),neL 3 2 (by decide),decide_false,decide_true,Bool.false_eq_true,twoE,eqS,Equations.proj]
    rfl
  · unfold predPR at2
    rw [chooseE,condNZ nz,macroChoiceOther _ _ _ _ oth,eqIfE',constE,eqT,ite_eq_right (neL 3 10 (by decide))]
    unfold UnifiedSource.predPR
    rw [UnifiedSource.switchRead,eqT]
    simp only [List.find?,neL 3 0 (by decide),neL 3 1 (by decide),neL 3 2 (by decide),decide_false,decide_true,Bool.false_eq_true]
    rw [eqIfE',constE,oneE,eqS]
    change (if ProperPrefix.stage s=lit 4 then _ else _)=_
    by_cases h:ProperPrefix.stage s=lit 4
    · rw [ite_eq_left h,ite_eq_left h,UnifiedSource.leafNodeRead,constE,twoE,eqS,Equations.proj,eqD,←UnifiedSource.leafRead];rfl
    · rw [ite_eq_right h,ite_eq_right h,UnifiedSource.leafNodeRead,constE,oneE,eqS,eqD,←UnifiedSource.leafRead];rfl
  · unfold receiptPR at2
    rw [chooseE,condNZ nz,macroChoiceOther _ _ _ _ oth,eqIfE',constE,eqT,ite_eq_right (neL 3 10 (by decide))]
    unfold UnifiedSource.receiptPR
    rw [UnifiedSource.switchRead,eqT]
    simp only [List.find?,neL 3 0 (by decide),neL 3 1 (by decide),neL 3 2 (by decide),decide_false,decide_true,Bool.false_eq_true,eqIfE',constE,oneE,eqS,twoE,Equations.proj]
    rfl
#print axioms inductionFrameResult
#print axioms inductionPrefixResult

end PALogic.Spec.PA.Signed.Preproof.FullSource
