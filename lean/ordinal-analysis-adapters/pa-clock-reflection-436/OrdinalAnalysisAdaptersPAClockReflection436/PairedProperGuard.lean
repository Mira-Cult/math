import OrdinalAnalysisAdaptersPAClockReflection436.PairedLocalRule
import OrdinalAnalysisAdaptersPAClockReflection436.ResourceIdentityCapStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace PALogic.Spec.PA.Signed.PairedProper
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.BoundedGuard Aperture.Code.BoundedReceiptGuard
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.PairedIdentity
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] formSubPR formHeightPR termHeightPR principalPR

def actualP : PR 1:=second
def dBody : PR 1:=one mateBodyP first
def dName : PR 1:=one mateNameP first
def dPos : PR 1:=one matePosP first
def dNeg : PR 1:=one mateNegP first
def plus : PR 1:=one plusP actualP
def minus : PR 1:=one minusP actualP
def word : PR 1:=one Identity.seqP actualP
def phase : PR 1:=one Identity.phaseP actualP
def saved : PR 1:=one Identity.replyP actualP
def positiveRule : PR 1:=two principalPR (positivePR plus) saved

def gNZ (p:PR 1):BoundedReceiptGuard := .less .zero p
def gMem (p w:PR 1):BoundedReceiptGuard := .equal (two memberPR' p w) (constant 1)

/-- The exact paired-validity Boolean, using the original numeric
substitution witness and the original paired state fields. -/
def rawGuard : BoundedReceiptGuard :=
  .both (gNZ (one formHeightPR dBody))
  (.both (gNZ (one termHeightPR dPos))
  (.both (gNZ (one termHeightPR dNeg))
  (.both (.equal (one termClosedPR dPos) (constant 1))
  (.both (.equal (one termClosedPR dNeg) (constant 1))
  (.both (.equal (two termEvalPR dPos .zero) (two termEvalPR dNeg .zero))
  (.both (.equal plus (two formSubPR dBody (pair dName dPos)))
  (.both (.equal minus (two formSubPR dBody (pair dName dNeg)))
  (.both (gMem (positivePR plus) word)
  (.both (gMem (negativePR minus) word)
  (.either (.equal phase .zero) (.both (.equal phase (constant 1)) (.both (gNZ (one first positiveRule)) (.both (gMem (one first (one second positiveRule)) word) (.either (.less (one first positiveRule) (constant 2)) (.either (.less (constant 2) (one first positiveRule)) (gMem (one second (one second positiveRule)) word))))))))))))))))
def rawGuardPR : PR 1 := rawGuard.accepts

private theorem positiveIff (x:M):Z<ₚx↔x≠Z := by
  constructor
  · intro h e;rw [e] at h;exact notLT _ h
  · intro h;rw [←pos h];exact leSucc (leZ _)

theorem rawGuardExact (q:M):at1 rawGuardPR q=O↔pairedValid q := by
  change accepted rawGuard q=O↔_
  rw [acceptsLocalModel]
  simp only [rawGuard,gNZ,gMem,holdsM]
  unfold at1
  simp only [oneE,twoE,constE,Equations.zero,pairE,fE,gE,
    positivePR,negativePR,dBody,dPos,dNeg,dName,actualP,plus,minus,word,phase,saved,positiveRule,positiveIff]
  change
    (at1 formHeightPR (mateDecode (F q)).body≠Z ∧
     at1 termHeightPR (mateDecode (F q)).termPos≠Z ∧
     at1 termHeightPR (mateDecode (F q)).termNeg≠Z ∧
     at1 termClosedPR (mateDecode (F q)).termPos=O ∧
     at1 termClosedPR (mateDecode (F q)).termNeg=O ∧
     at2 termEvalPR (mateDecode (F q)).termPos Z=at2 termEvalPR (mateDecode (F q)).termNeg Z ∧
     PairedIdentity.plusM (G q)=(mateDecode (F q)).pos ∧ minusM (G q)=(mateDecode (F q)).neg ∧
     member (rawPos (PairedIdentity.plusM (G q))) (Identity.seqM (G q)) ∧
     member (rawNeg (minusM (G q))) (Identity.seqM (G q)) ∧
     (Identity.phM (G q)=Z ∨
      Identity.phM (G q)=O ∧
        F (principalM (rawPos (PairedIdentity.plusM (G q))) (Identity.replyM (G q)))≠Z ∧
        member (F (G (principalM (rawPos (PairedIdentity.plusM (G q))) (Identity.replyM (G q))))) (Identity.seqM (G q)) ∧
        (F (principalM (rawPos (PairedIdentity.plusM (G q))) (Identity.replyM (G q)))<ₚlit 2 ∨
         lit 2<ₚF (principalM (rawPos (PairedIdentity.plusM (G q))) (Identity.replyM (G q))) ∨
         member (G (G (principalM (rawPos (PairedIdentity.plusM (G q))) (Identity.replyM (G q))))) (Identity.seqM (G q))))) ↔ _
  unfold pairedValid MateData.RealizesQF MateData.ValidQF sequentValid
  have nz : (O:M)≠Z:=Equations.nz _
  -- The guard distributes the phase-one implication and exposes the
  -- two directions of numerical inequality, but checks the same fields.
  generalize hx:F (principalM (rawPos (PairedIdentity.plusM (G q))) (Identity.replyM (G q)))=x
  generalize hp:Identity.phM (G q)=ph
  by_cases z:ph=Z <;> by_cases o:ph=O <;> by_cases t:x=lit 2 <;>
    simp_all [show (Z:M)≠O from fun e=>nz e.symm,←or_assoc,and_assoc,notLT]
  intros
  rcases leOrLt x (lit 2) with l|r
  · exact .inl (.inl ((ltOrEq l).resolve_right t))
  · exact .inl (.inr r)
#print axioms rawGuardExact
end PALogic.Spec.PA.Signed.PairedProper
