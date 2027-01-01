import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
namespace PALogic.Spec.PA.Signed.PairedPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed
open PALogic.Spec.PA.Signed.NormalizedIdentity (normal normalM view viewM)
open PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix (rawL rawR)
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

noncomputable def pairTailM (f:M):M:=
  if tag f=lit 7 then PairedProper.tail (normalM (pair7M f))
  else if F (eq9M f)=Z then lit 2 else PairedProper.tail (normalM (G (eq9M f)))
noncomputable def commonM (f:M):M:=if tag f=lit 7 then normMax (pairTailM f) (S (S (witness f))) else pairTailM f

theorem pairTailRead {k:Nat}(f:PR k)(v:Fin k→M):eval (pairTail f) v=pairTailM (eval f v):=by
  unfold pairTail pairTailM
  simp only [eqIfE',constE,oneE,tagRead,normal,pairE,Equations.zero,pair7Read,eq9Read,chooseE,fE,gE]
  by_cases h:tag (eval f v)=lit 7
  · rw [ite_eq_left h,ite_eq_left h];rfl
  · rw [ite_eq_right h,ite_eq_right h]
    by_cases z:F (eq9M (eval f v))=Z
    · rw [z,condZ,ite_eq_left rfl]
    · rw [condNZ z,ite_eq_right z];rfl
theorem commonRead {k:Nat}(f:PR k)(v:Fin k→M):eval (common f) v=commonM (eval f v):=by
  unfold common commonM
  simp only [eqIfE',constE,tagRead,normMaxExact,incE,witnessRead,pairTailRead]
theorem tailExact (s:M):tail s=commonM (frame s)⊕ₚ(lit 4⊖ₚstage s):=by
  unfold tail tailPR at1
  rw [addE,commonRead,subE,constE]
  rfl
theorem rankExact (s:M):rankM s=rank Z (tail s):=by
  unfold rankM rankPR rankExpr at1;rw [twoE,Equations.zero];rfl

theorem capExact (s:M):cap s=normMax (resourceBound (endM s))
  (normMax (SourceLeaf.envMax (MP.envM (frame s))) (if tag (frame s)=lit 7 then witness (frame s) else Z)):=by
  unfold cap capPR at1
  simp only [normMaxExact,oneE,eqIfE',constE,Equations.zero,tagRead,witnessRead]
  rfl

noncomputable def ruleAt (t f j:M):M:=
  if t=Z then viewM (lit 2) (rawPos (root f)) Z (rawNeg (rawL (root f)))
  else if t=O then viewM (lit 2) (rawPos (root f)) Z (rawPos (rawR (root f)))
  else if t=lit 2 then
    if tag f=lit 7 then viewM (lit 4) (rawNeg (rawL (root f))) (witness f)
      (if j=Z then pairN (lit 2) (witness f) else viewLeft (rawNeg (rawL (root f))) (witness f))
    else viewM (lit 2) (rawPos (rawR (root f))) Z (rawNeg (rawL (rawR (root f))))
  else if t=lit 3 then viewM (lit 2) (rawPos (rawR (root f))) Z (rawPos (rawR (rawR (root f))))
  else if t=lit 4 then viewM Z (F (G (eq9M f))) Z Z else Z

theorem ruleExact (s i:M):ruleM s i=ruleAt (stage s) (frame s) i:=by
  unfold ruleM rulePR ruleAt at2
  simp only [UnifiedSource.switch,eqIfE',constE,Equations.zero,oneE,Equations.proj,
    view,pairE,positivePR,rootRead,firstNegRead,firstPosRead,innerNegRead,innerPosRead,tagRead,witnessRead,eq9Read,fE,gE,chooseE,memberPR,twoE]
  have e0:push s (push i Fin.elim0) 0=s:=rfl
  have e1:push s (push i Fin.elim0) 1=i:=rfl
  rw [e0,e1]
  change _ = _
  simp only [show at1 stageP s=stage s from rfl,show at1 frameP s=frame s from rfl]
  simp only [show (lit 0:M)=Z from rfl,show (lit 1:M)=O from rfl]
  by_cases z:stage s=Z
  · rw [ite_eq_left z,ite_eq_left z];rfl
  · rw [ite_eq_right z,ite_eq_right z]
    by_cases o:stage s=O
    · rw [ite_eq_left o,ite_eq_left o];rfl
    · rw [ite_eq_right o,ite_eq_right o]
      by_cases t:stage s=lit 2
      · rw [ite_eq_left t,ite_eq_left t]
        by_cases h:tag (frame s)=lit 7
        · rw [ite_eq_left h,ite_eq_left h]
          by_cases zi:i=Z
          · rw [zi,condZ,ite_eq_left rfl];rfl
          · rw [condNZ zi,ite_eq_right zi];rfl
        · rw [ite_eq_right h,ite_eq_right h];rfl
      · rw [ite_eq_right t,ite_eq_right t];rfl

noncomputable def kindAt (t f i:M):M:=
  if t=lit 2 then if tag f=lit 7 then if i=Z then lit 2 else O else Z
  else if t=lit 3 then if F (eq9M f)=Z then Z else O else Z
theorem nextKindExact (s i:M):nextKind s i=kindAt (stage s) (frame s) i:=by
  unfold nextKind nextKindPR kindAt at2
  simp only [eqIfE',constE,Equations.zero,oneE,Equations.proj,tagRead,chooseE,eq9Read,fE]
  have e0:push s (push i Fin.elim0) 0=s:=rfl
  have e1:push s (push i Fin.elim0) 1=i:=rfl
  rw [e0,e1]
  change _ = _
  simp only [show at1 stageP s=stage s from rfl,show at1 frameP s=frame s from rfl]
  by_cases t:stage s=lit 2
  · rw [ite_eq_left t,ite_eq_left t]
    by_cases h:tag (frame s)=lit 7
    · rw [ite_eq_left h,ite_eq_left h]
      by_cases z:i=Z
      · rw [z,condZ,ite_eq_left rfl]
      · rw [condNZ z,ite_eq_right z];rfl
    · rw [ite_eq_right h,ite_eq_right h]
  · rw [ite_eq_right t,ite_eq_right t]
    by_cases h:stage s=lit 3
    · rw [ite_eq_left h,ite_eq_left h]
      by_cases z:F (eq9M (frame s))=Z
      · rw [z,condZ,ite_eq_left rfl]
      · rw [condNZ z,ite_eq_right z];rfl
    · rw [ite_eq_right h,ite_eq_right h]

noncomputable def payloadAt (s i:M):M:=
  if nextKind s i=Z then mkM (S (stage s)) (frame s)
  else if nextKind s i=O then normalM (if tag (frame s)=lit 7 then pair7M (frame s) else G (eq9M (frame s)))
  else if nextKind s i=lit 2 then resourceReach (witness (frame s)) (Identity.finiteOrdinal (lit 2))
  else Z

theorem nextPayloadExact (s i:M):nextPayload s i=payloadAt s i:=by
  unfold nextPayload nextPayloadPR payloadAt at2
  simp only [UnifiedSource.switch,eqIfE',constE,Equations.zero,oneE,Equations.proj,
    mk,pairE,incE,normal,gE,tagRead,pair7Read,eq9Read,resourcePred,twoE,witnessRead]
  rfl

theorem childTailExact (s i:M):childTail s i=
    if nextKind s i=Z then tail (nextPayload s i)
    else if nextKind s i=O then PairedProper.tail (nextPayload s i)
    else if nextKind s i=lit 2 then S (S (witness (frame s))) else Z:=by
  unfold childTail childTailPR at2
  simp only [UnifiedSource.switch,eqIfE',constE,Equations.zero,oneE,incE,Equations.proj,witnessRead]
  rfl

theorem targetTailExact (s i:M):targetTail s i=
    if F (ruleM s i)=lit 4 then commonM (frame s)
    else if stage s=lit 3 then commonM (frame s) else childTail s i:=by
  unfold targetTail targetTailPR at2
  simp only [eqIfE',constE,oneE,Equations.proj,commonRead,fE]
  rfl

theorem receiptExact (s i:M):receiptM s i=identityReceipt (rankM s):=by
  unfold receiptM receiptPR at2
  rw [oneE,oneE,Equations.proj]
  rfl

#print axioms ruleExact
#print axioms nextPayloadExact
#print axioms targetTailExact
end PALogic.Spec.PA.Signed.PairedPrefix
