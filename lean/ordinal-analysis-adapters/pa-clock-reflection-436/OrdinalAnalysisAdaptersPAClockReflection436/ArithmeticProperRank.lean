import OrdinalAnalysisAdaptersPAClockReflection436.ArithmeticProperCode
import OrdinalAnalysisAdaptersPAClockReflection436.ResourceBranch
import OrdinalAnalysisAdaptersPAClockReflection436.SourceLeafProper
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Arithmetic.Proper
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Arithmetic
open PALogic.Spec.PA.Signed.NormalizedIdentity (at4Expr at4ExprExact)
open PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem ne (n m:Nat)(h:n≠m):(lit n:M)≠lit m:=fun e=>h (litInjective _ _ e)
local notation "oneOrd" => consN (Z:M) Z

theorem rankValid (p:M):validM (at1 rankPR p)=O:=by rw [rankExact,scaledRankExact];exact SmallRank.rankValid _ _
theorem countPositive (p:M)(h:arithValid p Z):arithCount p≠Z:=by rw [arithCountRead];exact logicalSizePositive _ h.2.1
theorem rankLarge (p:M)(h:arithValid p Z):lessM oneOrd (at1 rankPR p)=O:=by
  rw [rankExact];exact SourceLeaf.scaledRankLarge _ _ (.inr (countPositive _ h))

theorem branchNonAbsence (p i:M)(h:arithValid p Z)(live:F (arithRule p i)≠Z):F (selected p i)≠lit 3:=by
  have q:=(nextValid p i h live).1.2.2
  rw [nextPayloadExact,arithForm,arithNodeM,fstPair] at q
  rcases q with z|o
  · rw [z.1];exact ne 0 3 (by decide)
  · rw [o.1];exact ne 1 3 (by decide)

theorem capExact (p:M):at1 capPR p=resourceBound (arithSeq p):=by unfold capPR at1;rw [oneE];rfl

theorem childCap (p i:M)(h:arithValid p Z)(live:F (arithRule p i)≠Z):at1 capPR (nextPayload p i)=at1 capPR p:=by
  rw [capExact,capExact,nextPayloadExact,arithSeq,arithNodeM,sndPair,resourceCons,ite_eq_right (branchNonAbsence p i h live)]

/-- For all-choice conjunction, pad both children to the same finite
rank immediately below the parent. Single chosen disjunction and
negation branches require no padding. -/
def commonTailPR :PR 1:=one pred (triplePR arithCountPR)
def childTailPR :PR 2:=triplePR (one arithCountPR nextPayloadPR)
def equalRankPR :PR 2:=eqIf (one first arithRulePR) (constant 1)
  (rankExpr .zero (one commonTailPR (.proj 0))) (one rankPR nextPayloadPR)
def equalRank (p i:M):M:=at2 equalRankPR p i
theorem commonTailExact (p:M):at1 commonTailPR p=P (triple (arithCount p)):=by
  unfold commonTailPR at1;rw [oneE,predE,tripleExact];rfl
theorem childTailExact (p i:M):at2 childTailPR p i=triple (arithCount (nextPayload p i)):=by
  unfold childTailPR at2;rw [tripleExact,oneE];rfl
theorem equalRankExact (p i:M):equalRank p i=
    if F (arithRule p i)=O then rank Z (at1 commonTailPR p) else at1 rankPR (nextPayload p i):=by
  unfold equalRank equalRankPR at2
  simp only [eqIfE',oneE,fE,constE,rankExpr,twoE,Equations.zero,Equations.proj]
  have rr:eval arithRulePR (push p (push i Fin.elim0))=arithRule p i:=arithRuleRead p i
  have v0:push p (push i Fin.elim0) 0=p:=rfl
  rw [rr,v0];rfl

theorem equalCoordinates (p i:M)(h:arithValid p Z)(live:F (arithRule p i)≠Z):
    at1 rankPR (nextPayload p i)=rank Z (at2 childTailPR p i)∧
      at2 childTailPR p i≤ₚat1 commonTailPR p∧appendM (rank Z (at1 commonTailPR p)) oneOrd=at1 rankPR p:=by
  have t:(arithCount p)≠Z:=countPositive p h
  rcases casesZS (arithCount p) with z|⟨a,z⟩
  · contradiction
  · have lt:=(nextValid p i h live).2
    have room:=tripleRoom lt
    rw [z,tripleSucc] at room
    rw [rankExact,scaledRankExact,childTailExact,commonTailExact,rankExact,scaledRankExact,z,tripleSucc,predS,rankFiniteSucc]
    have b:=lePred room
    exact ⟨rfl,leTrans (leStep _) b,rfl⟩

def receiptPR :PR 2:=
  eqIf (one first arithRulePR) (constant 1) (one identityPR (one rankPR (.proj 0)))
    (at4Expr regularReceiptPR .zero (one arithCountPR (.proj 0)) .zero (one arithCountPR nextPayloadPR))
def receipt (p i:M):M:=at2 receiptPR p i
theorem receiptExact (p i:M):receipt p i=
    if F (arithRule p i)=O then identityReceipt (at1 rankPR p)
    else SmallRank.at4 regularReceiptPR Z (arithCount p) Z (arithCount (nextPayload p i)):=by
  unfold receipt receiptPR at2
  simp only [eqIfE',oneE,fE,constE,Equations.proj,Equations.zero,at4ExprExact]
  have rr:eval arithRulePR (push p (push i Fin.elim0))=arithRule p i:=arithRuleRead p i
  have v0:push p (push i Fin.elim0) 0=p:=rfl
  rw [rr,v0];rfl

theorem stepReceipt (p i k:M)(h:arithValid p Z)(live:F (arithRule p i)≠Z):
    ReceiptInfo (receipt p i) (at1 rankPR p) (appendM (equalRank p i) oneOrd) k:=by
  rw [receiptExact,equalRankExact]
  by_cases t:F (arithRule p i)=O
  · rw [ite_eq_left t,ite_eq_left t,(equalCoordinates _ _ h live).2.2]
    have z:=identityInfo (at1 rankPR p) (rankValid p)
    exact ⟨z.1,z.2.1,z.2.2.1,z.2.2.2 ▸ leZ _⟩
  · rw [ite_eq_right t,ite_eq_right t,rankExact,rankExact]
    exact regularInfo _ _ _ _ _ (.inr ⟨rfl,(nextValid p i h live).2⟩) (fun e=>False.elim (notLT _ e))

/-- The actual QF truth guard forbids universal formulas. The original
principal view of a live arithmetic formula is therefore independent
of the reply (the chosen conjunction side is selected separately). -/
theorem arithRuleStable (p i j:M)(h:arithValid p Z):arithRule p i=arithRule p j:=by
  let C:=G (arithForm p)
  let a:=F (G C)
  let b:=G (G C)
  have sh:pairN (F (arithForm p)) C=arithForm p:=decodePair _
  have eq:pairN (F C) (pairN a b)=C:=by unfold a b;rw [decodePair,decodePair]
  have sign:F (arithForm p)=Z∨F (arithForm p)=O:=h.2.2.elim (fun z=>.inl z.1) (fun z=>.inr z.1)
  by_cases k3:F C=lit 3
  · have e:pairN (lit 3) (pairN a b)=C:=by rw [←k3,eq]
    rcases sign with sg|sg
    · have f:arithForm p=rawPos (pairN (lit 3) (pairN a b)):=by rw [rawPos,e,←sg,sh]
      rw [arithRule,arithRule,f,principalImpPos,principalImpPos]
    · have f:arithForm p=rawNeg (pairN (lit 3) (pairN a b)):=by rw [rawNeg,e,←sg,sh]
      rw [arithRule,arithRule,f,principalImpNeg,principalImpNeg]
  by_cases k4:F C=lit 4
  · have e:pairN (lit 4) (G C)=C:=by rw [←k4,decodePair]
    rcases sign with sg|sg
    · have f:arithForm p=rawPos (pairN (lit 4) (G C)):=by rw [rawPos,e,←sg,sh]
      rw [arithRule,arithRule,f,principalNegPos,principalNegPos]
    · have f:arithForm p=rawNeg (pairN (lit 4) (G C)):=by rw [rawNeg,e,←sg,sh]
      rw [arithRule,arithRule,f,principalNegNeg,principalNegNeg]
  by_cases k5:F C=lit 5
  · have k0:F C≠Z:=by rw [k5];exact ne 5 0 (by decide)
    have k1:F C≠O:=by rw [k5];exact ne 5 1 (by decide)
    have bad:=qfOther (F C) (G C) (Z:M) k0 k1 k3 k4
    rw [decodePair] at bad
    rcases h.2.2 with ⟨_,t⟩|⟨_,t⟩
    · exact False.elim (Equations.nz _ (bad.symm.trans t).symm)
    · exact False.elim (ne 0 2 (by decide) (bad.symm.trans t))
  rcases sign with sg|sg
  · have f:arithForm p=rawPos C:=by rw [rawPos,←sg,sh]
    rw [arithRule,arithRule,f,principalPosLiteral _ _ k3 k4 k5,principalPosLiteral _ _ k3 k4 k5]
  · have f:arithForm p=rawNeg C:=by rw [rawNeg,←sg,sh]
    rw [arithRule,arithRule,f,principalNegLiteral _ _ k3 k4 k5,principalNegLiteral _ _ k3 k4 k5]

theorem binaryRankEqual (p i j:M)(h:arithValid p Z)(t:F (arithRule p i)=O):equalRank p i=equalRank p j:=by
  rw [equalRankExact,equalRankExact,t,←arithRuleStable p i j h,t,ite_eq_left rfl,ite_eq_left rfl]

#print axioms stepReceipt
#print axioms childCap
#print axioms binaryRankEqual
end PALogic.Spec.PA.Signed.Arithmetic.Proper
