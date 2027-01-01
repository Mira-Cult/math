import OrdinalAnalysisAdaptersPAClockReflection436.MacroExpandLaws
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.MacroPrefix.K3
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
def Am (p:M):M:=impN (negN (argB p)) (negN (argA p))
def Bm (p:M):M:=impN (argA p) (argB p)
def root (p:M):M:=impN (Am p) (Bm p)
def w1m (p:M):M:=disjExtend (root p) (base p)
def w2m (p:M):M:=disjExtend (Bm p) (w1m p)
def w3m (p:M):M:=conjExtend (Am p) (w2m p) (saved p)
noncomputable def lastPrincipal (p:M):M:=if saved p=Z then rawPos (negN (argB p)) else rawNeg (negN (argA p))
theorem rootRead (p:M):at1 rootPR p=root p:=by
  unfold rootPR A B root Am Bm at1
  simp only [PALogic.Spec.PA.Certificate.NumericalCheck.imp, PALogic.Spec.PA.Certificate.NumericalCheck.neg,binModel,taggedModel,pairE,constE];rfl
private theorem ARead (p:M):at1 A p=Am p:=by unfold A Am at1;simp only [PALogic.Spec.PA.Certificate.NumericalCheck.imp,PALogic.Spec.PA.Certificate.NumericalCheck.neg,binModel,taggedModel,pairE,constE];rfl
private theorem BRead (p:M):at1 B p=Bm p:=by unfold B Bm at1;simp only [PALogic.Spec.PA.Certificate.NumericalCheck.imp,binModel,taggedModel,pairE,constE];rfl
private theorem w1Read (p:M):at1 w1 p=w1m p:=by unfold w1 at1;rw [twoE];change disjExtend (at1 rootPR p) (base p)=_;rw [rootRead];rfl
private theorem w2Read (p:M):at1 w2 p=w2m p:=by unfold w2 at1;rw [twoE];change disjExtend (at1 B p) (at1 w1 p)=_;rw [BRead,w1Read];rfl
private theorem w3Read (p:M):at1 w3 p=w3m p:=by unfold w3 at1;rw [threeEActual];change conjExtend (at1 A p) (at1 w2 p) (saved p)=_;rw [ARead,w2Read];rfl
def endWord (p:M):M:=at1 endPR p
def principal (p:M):M:=at1 principalPR p
def rule (p i:M):M:=at2 rulePR p i
def advance (p i:M):M:=at2 stepPR p i
def count (p:M):M:=at1 countPR p
def Valid (p:M):Prop:=at1 guardPR p=O

theorem guardExact (p:M):Valid p↔stage p<ₚlit 4∧member (rawPos (root p)) (base p)∧at1 formHeightPR (argA p)≠Z∧at1 formHeightPR (argB p)≠Z:=by
  unfold Valid guardPR;rw [validFieldsRead,rootRead]
  constructor
  · intro h;exact ⟨h.1,h.2.1,h.2.2.2 aP (by simp),h.2.2.2 bP (by simp)⟩
  · intro h;refine ⟨h.1,h.2.1,by unfold at1;rw [constE];exact Equations.nz _,?_⟩
    intro f hf;simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · exact h.2.2.1
    · exact h.2.2.2

theorem countRead (p:M):count p=macroCountM (root p) (stage p):=by unfold count countPR at1;rw [macroCountRead];change macroCountM (at1 rootPR p) (stage p)=_;rw [rootRead]

theorem endRead (p:M)(n:Nat)(hn:n<4)(h:stage p=lit n):endWord p=match n with | 0=>base p | 1=>w1m p | 2=>w2m p | _=>w3m p:=by
  unfold endWord endPR
  have H:n=0∨n=1∨n=2∨n=3:=by omega
  rcases H with rfl|rfl|rfl|rfl
  · rw [stageUnaryAt p 0 h _ baseP rfl];rfl
  · rw [stageUnaryAt p 1 h _ w1 rfl,w1Read];rfl
  · rw [stageUnaryAt p 2 h _ w2 rfl,w2Read];rfl
  · rw [stageUnaryAt p 3 h _ w3 rfl,w3Read];rfl

theorem principalRead (p:M)(n:Nat)(hn:n<4)(h:stage p=lit n):principal p=match n with | 0=>rawPos (root p) | 1=>rawPos (Bm p) | 2=>rawNeg (Am p) | _=>lastPrincipal p:=by
  unfold principal principalPR
  have H:n=0∨n=1∨n=2∨n=3:=by omega
  rcases H with rfl|rfl|rfl|rfl
  · rw [stageUnaryAt p 0 h _ (positivePR rootPR) rfl];unfold positivePR at1;rw [pairE,Equations.zero];change rawPos (at1 rootPR p)=_;rw [rootRead];rfl
  · rw [stageUnaryAt p 1 h _ (positivePR B) rfl];unfold positivePR at1;rw [pairE,Equations.zero];change rawPos (at1 B p)=_;rw [BRead];rfl
  · rw [stageUnaryAt p 2 h _ (negativePR A) rfl];unfold negativePR at1;rw [pairE,constE];change rawNeg (at1 A p)=_;rw [ARead];rfl
  · rw [stageUnaryAt p 3 h _ _ rfl]
    unfold at1;rw [chooseE];change cond (saved p) _ _=lastPrincipal p
    unfold lastPrincipal
    by_cases hs:saved p=Z
    · rw [hs,condZ,ite_eq_left rfl];simp only [positivePR,PALogic.Spec.PA.Certificate.NumericalCheck.neg,taggedModel,pairE,constE,Equations.zero];rfl
    · rw [condNZ hs,ite_eq_right hs];simp only [negativePR,PALogic.Spec.PA.Certificate.NumericalCheck.neg,taggedModel,pairE,constE];rfl

theorem ruleRead (p i:M):rule p i=macroRuleViewM (principal p) Z i:=by unfold rule rulePR at2;rw [macroRuleViewRead,oneE,Equations.proj,Equations.proj,Equations.zero];rfl

theorem principalMember (p:M)(h:Valid p):member (principal p) (endWord p):=by
  obtain ⟨n,hn,hs⟩:=belowLit 4 _ ((guardExact p).mp h).1
  rw [principalRead p n hn hs,endRead p n hn hs]
  have H:n=0∨n=1∨n=2∨n=3:=by omega
  rcases H with rfl|rfl|rfl|rfl
  · exact ((guardExact p).mp h).2.1
  · change member (rawPos (Bm p)) (w1m p);unfold w1m root;rw [disjExtendImp];exact memberTail _ _ _ (memberHead _ _)
  · change member (rawNeg (Am p)) (w2m p);unfold w2m Bm w1m root;simp only [disjExtendImp];exact memberTail _ _ _ (memberTail _ _ _ (memberHead _ _))
  · change member (lastPrincipal p) (w3m p)
    unfold lastPrincipal w3m Am;rw [conjExtendImp];split <;> exact memberHead _ _
#print axioms principalMember
end PALogic.Spec.PA.Signed.MacroPrefix.K3
