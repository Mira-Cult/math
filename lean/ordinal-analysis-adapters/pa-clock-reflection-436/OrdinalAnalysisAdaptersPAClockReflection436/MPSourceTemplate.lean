import OrdinalAnalysisAdaptersPAClockReflection436.SourceMPGenInversion
import OrdinalAnalysisAdaptersPAClockReflection436.IdentityProofGuard
import OrdinalAnalysisAdaptersPAClockReflection436.IdentityFiniteRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.MP
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

/-- An actual accepted source proof seed with its canonical formula,
current numerical valuation, and arbitrary retained side sequent.
Child seeds preserve the valuation. Generalization requires the
separate grounding construction. -/
def frame {k:Nat}(d f e w:PR k):PR k:=pair d (pair f (pair e w))
def frameM (d f e w:M):M:=pairN d (pairN f (pairN e w))
def proofP :PR 1:=first
def formP :PR 1:=one first second
def envP :PR 1:=one first (one second second)
def sideP :PR 1:=one second (one second second)
def proofM (p:M):M:=at1 proofP p
def formM (p:M):M:=at1 formP p
def envM (p:M):M:=at1 envP p
def sideM (p:M):M:=at1 sideP p
def frameEndPR :PR 1:=Identity.prepend (positivePR (one second formP)) sideP
def frameEnd (p:M):M:=at1 frameEndPR p
private theorem atOne (f g:PR 1)(x:M):at1 (one f g) x=at1 f (at1 g x):=by unfold at1;rw [oneE];rfl
private theorem atFirst (a b:M):at1 first (pairN a b)=a:=fstPair _ _
private theorem atSecond (a b:M):at1 second (pairN a b)=b:=sndPair _ _
theorem frameFields (d f e w:M):
    let p:=frameM d f e w
    proofM p=d∧formM p=f∧envM p=e∧sideM p=w := by
  simp only [frameM,proofM,formM,envM,sideM,proofP,formP,envP,sideP,atOne,atFirst,atSecond,true_and,and_true]
theorem frameExact {k:Nat}(d f e w:PR k)(v:Fin k→M):eval (frame d f e w) v=frameM (eval d v) (eval f v) (eval e v) (eval w v) := by
  simp [frame,frameM,pairE]
theorem frameEndExact (p:M):frameEnd p=consN (rawPos (G (formM p))) (sideM p) := by
  unfold frameEnd frameEndPR Identity.prepend positivePR at1
  simp only [incE,pairE,Equations.zero,oneE,gE];rfl
def pRawPR :PR 1:=one second (one (sourceFieldPR 0) proofP)
def qRawPR :PR 1:=one second (one (sourceFieldPR 1) proofP)
def implicationPR :PR 1:=pair (constant 3) (pair pRawPR qRawPR)
def pRaw (p:M):M:=at1 pRawPR p
def qRaw (p:M):M:=at1 qRawPR p
def implication (p:M):M:=at1 implicationPR p
theorem pRawExact (p:M):pRaw p=G (sourceField 0 (proofM p)) := by
  unfold pRaw pRawPR at1;rw [oneE,gE,oneE];rfl
theorem qRawExact (p:M):qRaw p=G (sourceField 1 (proofM p)) := by
  unfold qRaw qRawPR at1;rw [oneE,gE,oneE];rfl
theorem implicationExact (p:M):implication p=impN (pRaw p) (qRaw p) := by
  unfold implication implicationPR at1;rw [pairE,constE,pairE];rfl
def stage1EndPR :PR 1:=Identity.prepend (negativePR implicationPR) frameEndPR
def stage2EndPR :PR 1:=Identity.prepend (negativePR pRawPR) stage1EndPR
def stage1End (p:M):M:=at1 stage1EndPR p
def stage2End (p:M):M:=at1 stage2EndPR p
theorem stage1EndExact (p:M):stage1End p=consN (rawNeg (implication p)) (frameEnd p):=by
  unfold stage1End stage1EndPR Identity.prepend negativePR at1
  simp only [incE,pairE,constE];rfl
theorem stage2EndExact (p:M):stage2End p=consN (rawNeg (pRaw p)) (stage1End p):=by
  unfold stage2End stage2EndPR Identity.prepend negativePR at1
  simp only [incE,pairE,constE];rfl

/-- MP proof template: mode 0 cuts on P→Q, mode 1 cuts on P,
mode 2 introduces the negative implication conjunction. Mode 3
is an actual original accepted child frame; mode 4 an admitted
cut-free identity proof. -/
def modeP :PR 1:=first
def payloadP :PR 1:=second
def modeM (p:M):M:=at1 modeP p
def payloadM (p:M):M:=at1 payloadP p
def endPR :PR 1:=
  eqIf modeP (constant 1) (one stage1EndPR payloadP)
    (eqIf modeP (constant 2) (one stage2EndPR payloadP)
      (eqIf modeP (constant 4) (one Identity.seqP payloadP) (one frameEndPR payloadP)))
def endM (p:M):M:=at1 endPR p
theorem endExact (p:M):endM p=if modeM p=lit 1 then stage1End (payloadM p)
    else if modeM p=lit 2 then stage2End (payloadM p)
    else if modeM p=lit 4 then Identity.seqM (payloadM p) else frameEnd (payloadM p) := by
  unfold endM endPR at1
  simp only [eqIfE',oneE,constE]
  rfl
def firstChildPR :PR 1:=
  let d:=proofP
  let p:=one (sourceFieldPR 0) d
  let q:=one (sourceFieldPR 1) d
  frame (one (sourceChildPR 2) d) (mkImp p q) envP frameEndPR
def secondChildPR :PR 1:=
  let d:=proofP
  frame (one (sourceChildPR 3) d) (one (sourceFieldPR 0) d) envP stage1EndPR
def firstChild (p:M):M:=at1 firstChildPR p
def secondChild (p:M):M:=at1 secondChildPR p
theorem firstChildExact (s:M):firstChild s=frameM
    (sourceChild 2 (proofM s)) (at2 (mkImp (.proj 0) (.proj 1)) (sourceField 0 (proofM s)) (sourceField 1 (proofM s)))
    (envM s) (frameEnd s) := by
  unfold firstChild firstChildPR at1
  simp only [frameExact,oneE]
  -- mkImp is compositional on the exact canonical code inputs.
  unfold mkImp Certificate.NumericalCheck.imp
  rw [canonFE,binModel,rawModel,rawModel]
  simp only [oneE]
  change frameM (sourceChild 2 (proofM s)) (canonFN (impN (G (sourceField 0 (proofM s))) (G (sourceField 1 (proofM s))))) (envM s) (frameEnd s)=_
  unfold at2
  rw [canonFE,binModel,rawModel,rawModel,Equations.proj,Equations.proj]
  rfl
theorem secondChildExact (s:M):secondChild s=frameM
    (sourceChild 3 (proofM s)) (sourceField 0 (proofM s)) (envM s) (stage1End s) := by
  unfold secondChild secondChildPR at1
  simp only [frameExact,oneE]
  rfl

def nextPR :PR 2:=
  let s:=one payloadP (.proj 0)
  let t:=one modeP (.proj 0)
  let i:=PR.proj (1:Fin 2)
  chooseZero t (chooseZero i (pair (constant 3) (one firstChildPR s)) (pair (constant 1) s))
    (eqIf t (constant 1) (chooseZero i (pair (constant 3) (one secondChildPR s)) (pair (constant 2) s))
      (eqIf t (constant 2)
        (chooseZero i (pair (constant 4) (Identity.node .zero (one pRawPR s) (Identity.prepend (positivePR (one pRawPR s)) (one stage2EndPR s)) .zero))
          (pair (constant 4) (Identity.node .zero (one qRawPR s) (Identity.prepend (negativePR (one qRawPR s)) (one stage2EndPR s)) .zero)))
        (.proj 0)))
def nextM (p i:M):M:=at2 nextPR p i
private theorem condIf (a b c:M):cond a b c=if a=Z then b else c := by
  by_cases h:a=Z
  · rw [h,condZ,ite_eq_left (show (Z:M)=Z from rfl)]
  · rw [condNZ h,ite_eq_right h]
theorem nextExact (p i:M):nextM p i=
    if modeM p=Z then if i=Z then pairN (lit 3) (firstChild (payloadM p)) else pairN (lit 1) (payloadM p)
    else if modeM p=lit 1 then if i=Z then pairN (lit 3) (secondChild (payloadM p)) else pairN (lit 2) (payloadM p)
    else if modeM p=lit 2 then
      if i=Z then pairN (lit 4) (Identity.nodeM Z (pRaw (payloadM p)) (consN (rawPos (pRaw (payloadM p))) (stage2End (payloadM p))) Z)
      else pairN (lit 4) (Identity.nodeM Z (qRaw (payloadM p)) (consN (rawNeg (qRaw (payloadM p))) (stage2End (payloadM p))) Z)
    else p := by
  unfold nextM nextPR at2
  simp only [chooseE,eqIfE',Identity.nodeExact,Identity.prepend,incE,pairE,oneE,Equations.proj,Equations.zero,constE,positivePR,negativePR,condIf]
  rfl

/-- Exact template legality: source children retain the source proof
acceptance; identity branches are genuinely admitted cut-free states. -/
inductive Valid:M→Prop where
  | stage0 (s:M)(h:VProof (proofM s) (formM s))(tag:F (G (proofM s))=Z):Valid (pairN Z s)
  | stage1 (s:M)(h:VProof (proofM s) (formM s))(tag:F (G (proofM s))=Z):Valid (pairN O s)
  | stage2 (s:M)(h:VProof (proofM s) (formM s))(tag:F (G (proofM s))=Z):Valid (pairN (lit 2) s)
  | source (s:M)(h:VProof (proofM s) (formM s)):Valid (pairN (lit 3) s)
  | identity (p:M)(h:Identity.identityAdmitted p):Valid (pairN (lit 4) p)
private theorem stateFields (t s:M):modeM (pairN t s)=t∧payloadM (pairN t s)=s:=⟨fstPair _ _,sndPair _ _⟩
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
private theorem rootEnd (s:M):endM (pairN Z s)=frameEnd s := by
  obtain ⟨t,p⟩:=stateFields (Z:M) s
  rw [endExact,t,p]
  have n1:(Z:M)≠lit 1:=fun h=>Equations.nz Z h.symm
  have n2:(Z:M)≠lit 2:=fun h=>Equations.nz (lit 1) h.symm
  have n4:(Z:M)≠lit 4:=fun h=>Equations.nz (lit 3) h.symm
  rw [ite_eq_right n1,ite_eq_right n2,ite_eq_right n4]
private theorem secondEnd (s:M):endM (pairN O s)=stage1End s := by
  obtain ⟨t,p⟩:=stateFields (O:M) s
  rw [endExact,t,p,ite_eq_left (show (O:M)=lit 1 from rfl)]
private theorem conjunctionEnd (s:M):endM (pairN (lit 2) s)=stage2End s := by
  obtain ⟨t,p⟩:=stateFields (lit 2:M) s
  rw [endExact,t,p,ite_eq_right (litNe 2 1 (by decide)),ite_eq_left rfl]
private theorem sourceEnd (s:M):endM (pairN (lit 3) s)=frameEnd s := by
  obtain ⟨t,p⟩:=stateFields (lit 3:M) s
  rw [endExact,t,p,ite_eq_right (litNe 3 1 (by decide)),ite_eq_right (litNe 3 2 (by decide)),ite_eq_right (litNe 3 4 (by decide))]
private theorem identityEnd (p:M):endM (pairN (lit 4) p)=Identity.seqM p := by
  obtain ⟨t,s⟩:=stateFields (lit 4:M) p
  rw [endExact,t,s,ite_eq_right (litNe 4 1 (by decide)),ite_eq_right (litNe 4 2 (by decide)),ite_eq_left rfl]

theorem firstChildAccepted (s:M)(h:VProof (proofM s) (formM s))(tag:F (G (proofM s))=Z):
    VProof (proofM (firstChild s)) (formM (firstChild s)) := by
  rw [firstChildExact]
  have hh:=acceptedMPMachine _ _ h tag
  dsimp only at hh
  obtain ⟨d,f,e,w⟩:=frameFields (sourceChild 2 (proofM s))
    (at2 (mkImp (.proj 0) (.proj 1)) (sourceField 0 (proofM s)) (sourceField 1 (proofM s))) (envM s) (frameEnd s)
  rw [d,f];exact hh.2.2.2.1
theorem secondChildAccepted (s:M)(h:VProof (proofM s) (formM s))(tag:F (G (proofM s))=Z):
    VProof (proofM (secondChild s)) (formM (secondChild s)) := by
  rw [secondChildExact]
  have hh:=acceptedMPMachine _ _ h tag
  dsimp only at hh
  obtain ⟨d,f,e,w⟩:=frameFields (sourceChild 3 (proofM s)) (sourceField 0 (proofM s)) (envM s) (stage1End s)
  rw [d,f];exact hh.2.2.2.2.1
theorem firstChildEnd (s:M):frameEnd (firstChild s)=consN (rawPos (implication s)) (frameEnd s) := by
  rw [firstChildExact,frameEndExact]
  obtain ⟨d,f,e,w⟩:=frameFields (sourceChild 2 (proofM s))
    (at2 (mkImp (.proj 0) (.proj 1)) (sourceField 0 (proofM s)) (sourceField 1 (proofM s))) (envM s) (frameEnd s)
  rw [f,w,implicationExact,pRawExact,qRawExact]
  unfold at2
  rw [rawImp,Equations.proj,Equations.proj];rfl
theorem secondChildEnd (s:M):frameEnd (secondChild s)=consN (rawPos (pRaw s)) (stage1End s) := by
  rw [secondChildExact,frameEndExact]
  obtain ⟨d,f,e,w⟩:=frameFields (sourceChild 3 (proofM s)) (sourceField 0 (proofM s)) (envM s) (stage1End s)
  rw [f,w,pRawExact]
theorem sourceNextValid (p i:M)(h:Valid p):Valid (nextM p i) := by
  cases h with
  | stage0 s h tag=>
    obtain ⟨t,v⟩:=stateFields (Z:M) s
    rw [nextExact,t,v,ite_eq_left (show (Z:M)=Z from rfl)]
    by_cases z:i=Z
    · rw [ite_eq_left z];exact Valid.source _ (firstChildAccepted s h tag)
    · rw [ite_eq_right z];exact Valid.stage1 _ h tag
  | stage1 s h tag=>
    obtain ⟨t,v⟩:=stateFields (O:M) s
    rw [nextExact,t,v,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left (show (O:M)=lit 1 from rfl)]
    by_cases z:i=Z
    · rw [ite_eq_left z];exact Valid.source _ (secondChildAccepted s h tag)
    · rw [ite_eq_right z];exact Valid.stage2 _ h tag
  | stage2 s h tag=>
    obtain ⟨t,v⟩:=stateFields (lit 2:M) s
    rw [nextExact,t,v,ite_eq_right (show (lit 2:M)≠Z from Equations.nz _),ite_eq_right (litNe 2 1 (by decide)),ite_eq_left rfl]
    have read:=acceptedMPMachine _ _ h tag
    dsimp only at read
    by_cases z:i=Z
    · rw [ite_eq_left z]
      apply Valid.identity
      apply (Identity.identityAdmittedExact _).mpr
      obtain ⟨ph,fo,se,_⟩:=Identity.nodeFields (Z:M) (pRaw s) (consN (rawPos (pRaw s)) (stage2End s)) Z
      unfold Identity.validIdentity;rw [ph,fo,se]
      refine ⟨?_,memberHead _ _,?_,.inl rfl,fun e=>False.elim (Equations.nz _ e.symm)⟩
      · rw [pRawExact];exact ((vFormIff _).mp read.1).2
      · rw [stage2EndExact];exact memberTail _ _ _ (memberHead _ _)
    · rw [ite_eq_right z]
      apply Valid.identity
      apply (Identity.identityAdmittedExact _).mpr
      obtain ⟨ph,fo,se,_⟩:=Identity.nodeFields (Z:M) (qRaw s) (consN (rawNeg (qRaw s)) (stage2End s)) Z
      unfold Identity.validIdentity;rw [ph,fo,se]
      refine ⟨?_,?_,memberHead _ _,.inl rfl,fun e=>False.elim (Equations.nz _ e.symm)⟩
      · rw [qRawExact];exact ((vFormIff _).mp read.2.1).2
      · have root:member (rawPos (qRaw s)) (frameEnd s):=by
          rw [frameEndExact,qRawExact,read.2.2.1];exact memberHead _ _
        rw [stage2EndExact,stage1EndExact]
        exact memberTail _ _ _ (memberTail _ _ _ (memberTail _ _ _ root))
  | source s h=>
    obtain ⟨t,v⟩:=stateFields (lit 3:M) s
    rw [nextExact,t,v,ite_eq_right (show (lit 3:M)≠Z from Equations.nz _),ite_eq_right (litNe 3 1 (by decide)),ite_eq_right (litNe 3 2 (by decide))]
    exact Valid.source _ h
  | identity p h=>
    obtain ⟨t,v⟩:=stateFields (lit 4:M) p
    rw [nextExact,t,v,ite_eq_right (show (lit 4:M)≠Z from Equations.nz _),ite_eq_right (litNe 4 1 (by decide)),ite_eq_right (litNe 4 2 (by decide))]
    exact Valid.identity _ h

/-- Actual cut premises for the two finite MP template cuts. -/
theorem firstCutPremise (s i:M):endM (nextM (pairN Z s) i)=consN (if i=Z then rawPos (implication s) else rawNeg (implication s)) (frameEnd s) := by
  obtain ⟨t,v⟩:=stateFields (Z:M) s
  rw [nextExact,t,v,ite_eq_left (show (Z:M)=Z from rfl)]
  by_cases z:i=Z
  · rw [ite_eq_left z,sourceEnd,firstChildEnd,ite_eq_left z]
  · rw [ite_eq_right z]
    change endM (pairN O s)=_
    rw [secondEnd,stage1EndExact,ite_eq_right z]
theorem secondCutPremise (s i:M):endM (nextM (pairN O s) i)=consN (if i=Z then rawPos (pRaw s) else rawNeg (pRaw s)) (stage1End s) := by
  obtain ⟨t,v⟩:=stateFields (O:M) s
  rw [nextExact,t,v,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left (show (O:M)=lit 1 from rfl)]
  by_cases z:i=Z
  · rw [ite_eq_left z,sourceEnd,secondChildEnd,ite_eq_left z]
  · rw [ite_eq_right z,conjunctionEnd,stage2EndExact,ite_eq_right z]
theorem conjunctionPremise (s i:M):
    member (rawNeg (implication s)) (stage2End s)∧
    principalM (rawNeg (implication s)) i=pv 1 (rawPos (pRaw s)) (rawNeg (qRaw s))∧
    endM (nextM (pairN (lit 2) s) i)=consN (if i=Z then rawPos (pRaw s) else rawNeg (qRaw s)) (stage2End s) := by
  refine ⟨?_,?_,?_⟩
  · rw [stage2EndExact,stage1EndExact];exact memberTail _ _ _ (memberHead _ _)
  · rw [implicationExact,principalImpNeg]
  · obtain ⟨t,v⟩:=stateFields (lit 2:M) s
    rw [nextExact,t,v,ite_eq_right (show (lit 2:M)≠Z from Equations.nz _),ite_eq_right (litNe 2 1 (by decide)),ite_eq_left rfl]
    by_cases z:i=Z
    · rw [ite_eq_left z,identityEnd,ite_eq_left z];exact (Identity.nodeFields _ _ _ _).2.2.1
    · rw [ite_eq_right z,identityEnd,ite_eq_right z];exact (Identity.nodeFields _ _ _ _).2.2.1
#print axioms sourceNextValid
#print axioms firstCutPremise
#print axioms secondCutPremise
#print axioms conjunctionPremise
end PALogic.Spec.PA.Signed.MP
