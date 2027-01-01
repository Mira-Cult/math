import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixCode
import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceLeafRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
namespace PALogic.Spec.PA.Signed.PairedPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.PairedIdentity
open PALogic.Spec.PA.Signed.NormalizedIdentity (normal normalM view viewM)
open PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix (lP rP rawL rawR leftRead rightRead)
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M] {k:Nat}
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

def root (f:M):M:=ground (G (MP.formM f)) (MP.envM f)
def tag (f:M):M:=F (G (MP.proofM f))
abbrev base (f:M):M:=GroundedMP.frameEnd f
def w1 (f:M):M:=consN (rawNeg (rawL (root f))) (base f)
def w2 (f:M):M:=Identity.disjExtend (root f) (base f)
def w3 (f:M):M:=consN (rawNeg (rawL (rawR (root f)))) (w2 f)
def w4 (f:M):M:=Identity.disjExtend (rawR (root f)) (w2 f)
def pair7M (f:M):M:=at1 pair7PR f
def eq9M (f:M):M:=at1 eq9PR f
def witness (f:M):M:=at1 witness7PR f

theorem rootRead (f:PR k)(v:Fin k→M):eval (rootOf f) v=root (eval f v):=by
  unfold rootOf root
  rw [groundPrinter,oneE,oneE,gE,oneE]
  rfl
theorem tagRead (f:PR k)(v:Fin k→M):eval (tagOf f) v=tag (eval f v):=by
  unfold tagOf tag SourceLeaf.sourceTag
  simp only [oneE,fE,gE];rfl
theorem baseRead (f:PR k)(v:Fin k→M):eval (baseOf f) v=base (eval f v):=by unfold baseOf base;rw [oneE];rfl
theorem firstNegRead (f:PR k)(v:Fin k→M):eval (firstNeg f) v=rawNeg (rawL (root (eval f v))):=by unfold firstNeg negativePR;rw [pairE,constE,leftRead,rootRead];rfl
theorem firstPosRead (f:PR k)(v:Fin k→M):eval (firstPos f) v=rawPos (rawR (root (eval f v))):=by unfold firstPos positivePR;rw [pairE,Equations.zero,rightRead,rootRead];rfl
theorem innerNegRead (f:PR k)(v:Fin k→M):eval (innerNeg f) v=rawNeg (rawL (rawR (root (eval f v)))):=by unfold innerNeg negativePR;rw [pairE,constE,leftRead,rightRead,rootRead];rfl
theorem innerPosRead (f:PR k)(v:Fin k→M):eval (innerPos f) v=rawPos (rawR (rawR (root (eval f v)))):=by unfold innerPos positivePR;rw [pairE,Equations.zero,rightRead,rightRead,rootRead];rfl

theorem w1Read (f:PR k)(v:Fin k→M):eval (upToFirstLeft f) v=w1 (eval f v):=by
  unfold upToFirstLeft w1 Identity.prepend;rw [incE,pairE,firstNegRead,baseRead];rfl
theorem w2Read (f:PR k)(v:Fin k→M):eval (upToFirstBoth f) v=w2 (eval f v):=by
  unfold upToFirstBoth w2;rw [twoE,rootRead,baseRead];rfl
theorem w3Read (f:PR k)(v:Fin k→M):eval (upToSecondLeft f) v=w3 (eval f v):=by
  unfold upToSecondLeft w3 Identity.prepend;rw [incE,pairE,innerNegRead,w2Read];rfl
theorem w4Read (f:PR k)(v:Fin k→M):eval (upToSecondBoth f) v=w4 (eval f v):=by
  unfold upToSecondBoth w4;rw [twoE,rightRead,rootRead,w2Read];rfl

theorem pair7Read (f:PR k)(v:Fin k→M):eval (pair7 f) v=pair7M (eval f v):=by unfold pair7 pair7M;rw [oneE]
theorem eq9Read (f:PR k)(v:Fin k→M):eval (eq9 f) v=eq9M (eval f v):=by unfold eq9 eq9M;rw [oneE]
theorem witnessRead (f:PR k)(v:Fin k→M):eval (witness7 f) v=witness (eval f v):=by unfold witness witness7;rw [oneE]

noncomputable def endAt (t f:M):M:=if t=Z then base f else if t=O then w1 f else
    if t=lit 2 then w2 f else if t=lit 3 then w3 f else if t=lit 4 then w4 f else Z

theorem endExact (s:M):endM s=endAt (stage s) (frame s):=by
  unfold endM endPR endAt at1
  simp only [UnifiedSource.switch,eqIfE',constE,Equations.zero,baseRead,w1Read,w2Read,w3Read,w4Read]
  rfl

def Valid (s d:M):Prop:=
  VProof (MP.proofM (frame s)) (MP.formM (frame s)) ∧
  G (MP.proofM (frame s))≤ₚd ∧
  ((tag (frame s)=lit 7∧stage s<ₚlit 3) ∨
   (tag (frame s)=lit 9∧(stage s<ₚlit 4∨stage s=lit 4∧F (eq9M (frame s))=Z))) ∧
  member (pairN (lit 3) Z) (base (frame s))

theorem guardExact (s d:M):at2 guardPR s d=O↔Valid s d:=by
  unfold guardPR Valid at2
  change eval (Preproof.andBit _ (Preproof.andBit _ _)) _=O↔_
  rw [andBitRead,andBitRead]
  simp only [twoE,oneE,Equations.proj,SourceLeaf.frameGuardExact,eqIfE',constE,tagRead,baseRead,absentPR,pairE,Equations.zero]
  let v:=push s (push d Fin.elim0)
  have eqF:eval (one frameP (.proj 0)) v=frame s:=by rw [oneE,Equations.proj];rfl
  have eqT:eval (one stageP (.proj 0)) v=stage s:=by rw [oneE,Equations.proj];rfl
  change (VProof (MP.proofM (frame s)) (MP.formM (frame s)) ∧ G (MP.proofM (frame s))≤ₚd) ∧
    (if tag (frame s)=lit 7 then eval (ltIf (one stageP (.proj 0)) (constant 3) (constant 1) .zero) v
     else if tag (frame s)=lit 9 then eval (ltIf (one stageP (.proj 0)) (constant 4) (constant 1)
        (eqIf (one stageP (.proj 0)) (constant 4) (chooseZero (one first (eq9 (one frameP (.proj 0)))) (constant 1) .zero) .zero)) v
     else Z)=O ∧ member (pairN (lit 3) Z) (base (frame s)) ↔ _
  by_cases h7:tag (frame s)=lit 7
  · simp only [h7,ite_true]
    by_cases t:stage s<ₚlit 3
    · rw [ltIfYes _ _ _ _ _ (by rw [eqT,constE];exact t),constE]
      simp [t,litNe 7 9 (by decide),show (lit 1:M)=O from rfl,member,and_assoc]
    · rw [ltIfNo _ _ _ _ _ (by rw [eqT,constE];exact (leOrLt _ _).resolve_right t),Equations.zero]
      simp [t,litNe 7 9 (by decide),show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
  · simp only [h7,ite_false]
    by_cases h9:tag (frame s)=lit 9
    · simp only [h9,ite_true]
      by_cases t:stage s<ₚlit 4
      · rw [ltIfYes _ _ _ _ _ (by rw [eqT,constE];exact t),constE]
        simp [t,show (lit 1:M)=O from rfl,member,and_assoc]
      · rw [ltIfNo _ _ _ _ _ (by rw [eqT,constE];exact (leOrLt _ _).resolve_right t)]
        simp only [eqIfE',constE,eqT,chooseE,oneE,fE,eq9Read,eqF,Equations.zero]
        by_cases e:stage s=lit 4 <;> by_cases z:F (eq9M (frame s))=Z <;>
          simp [t,e,z,condZ,condNZ,show (lit 1:M)=O from rfl,
            show (Z:M)≠O from fun e=>Equations.nz _ e.symm,member,and_assoc,notLT]
    · simp [h9,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]

#print axioms endExact
#print axioms guardExact
end PALogic.Spec.PA.Signed.PairedPrefix
