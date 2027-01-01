import OrdinalAnalysisAdaptersPAClockReflection436.MacroPrefixBounds
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.MacroPrefix.K2
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
/-- Model readback of the K2 macro's exact raw source fields and fixed
prefix words. -/
def Am (p:M):M:=impN (argA p) (impN (argB p) (argC p))
def Bm (p:M):M:=impN (argA p) (argB p)
def Cm (p:M):M:=impN (argA p) (argC p)
def root (p:M):M:=impN (Am p) (impN (Bm p) (Cm p))
def w1m (p:M):M:=disjExtend (root p) (base p)
def w2m (p:M):M:=disjExtend (impN (Bm p) (Cm p)) (w1m p)
def w3m (p:M):M:=disjExtend (Cm p) (w2m p)
def w4m (p:M):M:=conjExtend (Am p) (w3m p) O
def w5m (p:M):M:=conjExtend (impN (argB p) (argC p)) (w4m p) Z

theorem rootRead (p:M):at1 rootPR p=root p:=by
  unfold rootPR A B C root Am Bm Cm at1
  simp only [PALogic.Spec.PA.Certificate.NumericalCheck.imp,binModel,taggedModel,pairE,constE];rfl
private theorem ARead (p:M):at1 A p=Am p:=by unfold A Am at1;simp only [PALogic.Spec.PA.Certificate.NumericalCheck.imp,binModel,taggedModel,pairE,constE];rfl
private theorem BRead (p:M):at1 B p=Bm p:=by unfold B Bm at1;simp only [PALogic.Spec.PA.Certificate.NumericalCheck.imp,binModel,taggedModel,pairE,constE];rfl
private theorem CRead (p:M):at1 C p=Cm p:=by unfold C Cm at1;simp only [PALogic.Spec.PA.Certificate.NumericalCheck.imp,binModel,taggedModel,pairE,constE];rfl
private theorem w1Read (p:M):at1 w1 p=w1m p:=by unfold w1 at1;rw [twoE];change disjExtend (at1 rootPR p) (base p)=_;rw [rootRead];rfl
private theorem w2Read (p:M):at1 w2 p=w2m p:=by unfold w2 at1;rw [twoE];simp only [PALogic.Spec.PA.Certificate.NumericalCheck.imp,binModel,taggedModel,pairE,constE];change disjExtend (impN (at1 B p) (at1 C p)) (at1 w1 p)=_;rw [BRead,CRead,w1Read];rfl
private theorem w3Read (p:M):at1 w3 p=w3m p:=by unfold w3 at1;rw [twoE];change disjExtend (at1 C p) (at1 w2 p)=_;rw [CRead,w2Read];rfl
private theorem w4Read (p:M):at1 w4 p=w4m p:=by unfold w4 at1;rw [threeEActual,constE];change conjExtend (at1 A p) (at1 w3 p) O=_;rw [ARead,w3Read];rfl
private theorem w5Read (p:M):at1 w5 p=w5m p:=by unfold w5 at1;rw [threeEActual,Equations.zero];simp only [PALogic.Spec.PA.Certificate.NumericalCheck.imp,binModel,taggedModel,pairE,constE];change conjExtend (impN (argB p) (argC p)) (at1 w4 p) Z=_;rw [w4Read];rfl

def endWord (p:M):M:=at1 endPR p
def principal (p:M):M:=at1 principalPR p
def rule (p i:M):M:=at2 rulePR p i
def advance (p i:M):M:=at2 stepPR p i
def count (p:M):M:=at1 countPR p
def Valid (p:M):Prop:=at1 guardPR p=O

theorem guardExact (p:M):Valid p↔stage p<ₚlit 6∧member (rawPos (root p)) (base p)∧
    at1 formHeightPR (argA p)≠Z∧at1 formHeightPR (argB p)≠Z∧at1 formHeightPR (argC p)≠Z:=by
  unfold Valid guardPR
  rw [validFieldsRead,rootRead]
  constructor
  · intro h;refine ⟨h.1,h.2.1,h.2.2.2 aP (by simp),h.2.2.2 bP (by simp),h.2.2.2 cP (by simp)⟩
  · intro h;refine ⟨h.1,h.2.1,by unfold at1;rw [constE];exact Equations.nz _,?_⟩
    intro f hf;simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2

theorem countRead (p:M):count p=macroCountM (root p) (stage p):=by unfold count countPR at1;rw [macroCountRead];change macroCountM (at1 rootPR p) (stage p)=_;rw [rootRead]

theorem endRead (p:M)(n:Nat)(hn:n<6)(h:stage p=lit n):endWord p=match n with
    | 0=>base p | 1=>w1m p | 2=>w2m p | 3=>w3m p | 4=>w4m p | _=>w5m p:=by
  unfold endWord endPR
  have H:n=0∨n=1∨n=2∨n=3∨n=4∨n=5:=by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [stageUnaryAt p 0 h _ baseP rfl];rfl
  · rw [stageUnaryAt p 1 h _ w1 rfl,w1Read];rfl
  · rw [stageUnaryAt p 2 h _ w2 rfl,w2Read];rfl
  · rw [stageUnaryAt p 3 h _ w3 rfl,w3Read];rfl
  · rw [stageUnaryAt p 4 h _ w4 rfl,w4Read];rfl
  · rw [stageUnaryAt p 5 h _ w5 rfl,w5Read];rfl

theorem principalRead (p:M)(n:Nat)(hn:n<6)(h:stage p=lit n):principal p=match n with
    | 0=>rawPos (root p) | 1=>rawPos (impN (Bm p) (Cm p)) | 2=>rawPos (Cm p)
    | 3=>rawNeg (Am p) | 4=>rawNeg (impN (argB p) (argC p)) | _=>rawNeg (Bm p):=by
  unfold principal principalPR
  have H:n=0∨n=1∨n=2∨n=3∨n=4∨n=5:=by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [stageUnaryAt p 0 h _ (positivePR rootPR) rfl];unfold positivePR at1;rw [pairE,Equations.zero];change rawPos (at1 rootPR p)=_;rw [rootRead];rfl
  · rw [stageUnaryAt p 1 h _ (positivePR (PALogic.Spec.PA.Certificate.NumericalCheck.imp B C)) rfl];unfold positivePR at1;rw [pairE,Equations.zero];simp only [PALogic.Spec.PA.Certificate.NumericalCheck.imp,binModel,taggedModel,pairE,constE];change rawPos (impN (at1 B p) (at1 C p))=_;rw [BRead,CRead]
  · rw [stageUnaryAt p 2 h _ (positivePR C) rfl];unfold positivePR at1;rw [pairE,Equations.zero];change rawPos (at1 C p)=_;rw [CRead];rfl
  · rw [stageUnaryAt p 3 h _ (negativePR A) rfl];unfold negativePR at1;rw [pairE,constE];change rawNeg (at1 A p)=_;rw [ARead];rfl
  · rw [stageUnaryAt p 4 h _ (negativePR (PALogic.Spec.PA.Certificate.NumericalCheck.imp bP cP)) rfl];unfold negativePR at1;rw [pairE,constE];simp only [PALogic.Spec.PA.Certificate.NumericalCheck.imp,binModel,taggedModel,pairE,constE];rfl
  · rw [stageUnaryAt p 5 h _ (negativePR B) rfl];unfold negativePR at1;rw [pairE,constE];change rawNeg (at1 B p)=_;rw [BRead];rfl

theorem ruleRead (p i:M):rule p i=macroRuleViewM (principal p) Z i:=by unfold rule rulePR at2;rw [macroRuleViewRead,oneE,Equations.proj,Equations.proj,Equations.zero];rfl

/-- Every admitted stage already contains the exact current principal. -/
theorem principalMember (p:M)(h:Valid p):member (principal p) (endWord p):=by
  have hv:=(guardExact p).mp h
  obtain ⟨n,hn,hs⟩:=belowLit 6 _ hv.1
  rw [principalRead p n hn (hs),endRead p n hn hs]
  have H:n=0∨n=1∨n=2∨n=3∨n=4∨n=5:=by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hv.2.1
  · unfold w1m root;rw [disjExtendImp];exact memberTail _ _ _ (memberHead _ _)
  · unfold w2m;rw [disjExtendImp];exact memberTail _ _ _ (memberHead _ _)
  · unfold w3m w2m w1m root Cm;rw [disjExtendImp,disjExtendImp,disjExtendImp]
    exact memberTail _ _ _ (memberTail _ _ _ (memberTail _ _ _ (memberTail _ _ _ (memberHead _ _))))
  · unfold w4m Am;rw [conjExtendImp,ite_eq_right (show (O:M)≠Z from Equations.nz _)];exact memberHead _ _
  · unfold w5m w4m w3m w2m Am;simp only [conjExtendImp,ite_eq_left rfl,ite_eq_right (show (O:M)≠Z from Equations.nz _),Cm,disjExtendImp]
    exact memberTail _ _ _ (memberTail _ _ _ (memberTail _ _ _ (memberTail _ _ _ (memberHead _ _))))
#print axioms guardExact
#print axioms endRead
#print axioms principalMember
end PALogic.Spec.PA.Signed.MacroPrefix.K2
