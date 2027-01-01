import OrdinalAnalysisAdaptersPAClockReflection436.MacroExpandLaws
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.MacroPrefix.AllVacuous
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
def Cm (p:M):M:=allN (argA p) (argB p)
def root (p:M):M:=impN (argB p) (Cm p)
def w1m (p:M):M:=disjExtend (root p) (base p)
theorem rootRead (p:M):at1 rootPR p=root p:=by
  unfold rootPR C root Cm at1
  simp only [PALogic.Spec.PA.Certificate.NumericalCheck.imp,PALogic.Spec.PA.Certificate.NumericalCheck.all,binModel,taggedModel,pairE,constE];rfl
private theorem CRead (p:M):at1 C p=Cm p:=by unfold C Cm at1;simp only [PALogic.Spec.PA.Certificate.NumericalCheck.all,binModel,taggedModel,pairE,constE];rfl
private theorem w1Read (p:M):at1 w1 p=w1m p:=by unfold w1 at1;rw [twoE];change disjExtend (at1 rootPR p) (base p)=_;rw [rootRead];rfl
def endWord (p:M):M:=at1 endPR p
def principal (p:M):M:=at1 principalPR p
def rule (p i:M):M:=at2 rulePR p i
def advance (p i:M):M:=at2 stepPR p i
def count (p:M):M:=at1 countPR p
def Valid (p:M):Prop:=at1 guardPR p=O

theorem guardExact (p:M):Valid p↔stage p<ₚlit 2∧member (rawPos (root p)) (base p)∧
    at1 formHeightPR (argB p)≠Z∧at2 freePR (argB p) (argA p)=Z:=by
  unfold Valid guardPR;rw [validFieldsRead,rootRead]
  have ef:at1 (eqIf (two freePR bP aP) .zero (constant 1) .zero) p≠Z↔at2 freePR (argB p) (argA p)=Z:=by
    unfold at1;rw [eqIfE',twoE,Equations.zero,constE]
    change (if at2 freePR (argB p) (argA p)=Z then O else Z)≠Z↔_
    split
    · exact ⟨fun _=>by assumption,fun _=>Equations.nz _⟩
    · exact ⟨fun hn=>False.elim (hn rfl),fun he=>False.elim (by contradiction)⟩
  constructor
  · intro h;exact ⟨h.1,h.2.1,h.2.2.2 bP (by simp),ef.mp h.2.2.1⟩
  · intro h;refine ⟨h.1,h.2.1,ef.mpr h.2.2.2,?_⟩
    intro f hf;have e:f=bP:=by simpa using hf
    subst f;exact h.2.2.1

theorem countRead (p:M):count p=macroCountM (root p) (stage p):=by unfold count countPR at1;rw [macroCountRead];change macroCountM (at1 rootPR p) (stage p)=_;rw [rootRead]

theorem endRead (p:M)(n:Nat)(hn:n<2)(h:stage p=lit n):endWord p=match n with | 0=>base p | _=>w1m p:=by
  unfold endWord endPR
  have H:n=0∨n=1:=by omega
  rcases H with rfl|rfl
  · rw [stageUnaryAt p 0 h _ baseP rfl];rfl
  · rw [stageUnaryAt p 1 h _ w1 rfl,w1Read];rfl

theorem principalRead (p:M)(n:Nat)(hn:n<2)(h:stage p=lit n):principal p=match n with | 0=>rawPos (root p) | _=>rawPos (Cm p):=by
  unfold principal principalPR
  have H:n=0∨n=1:=by omega
  rcases H with rfl|rfl
  · rw [stageUnaryAt p 0 h _ (positivePR rootPR) rfl];unfold positivePR at1;rw [pairE,Equations.zero];change rawPos (at1 rootPR p)=_;rw [rootRead];rfl
  · rw [stageUnaryAt p 1 h _ (positivePR C) rfl];unfold positivePR at1;rw [pairE,Equations.zero];change rawPos (at1 C p)=_;rw [CRead];rfl

theorem ruleRead (p i:M):rule p i=macroRuleViewM (principal p) i i:=by unfold rule rulePR at2;rw [macroRuleViewRead,oneE];simp only [Equations.proj];rfl
theorem principalMember (p:M)(h:Valid p):member (principal p) (endWord p):=by
  obtain ⟨n,hn,hs⟩:=belowLit 2 _ ((guardExact p).mp h).1
  rw [principalRead p n hn hs,endRead p n hn hs]
  have H:n=0∨n=1:=by omega
  rcases H with rfl|rfl
  · exact ((guardExact p).mp h).2.1
  · change member (rawPos (Cm p)) (w1m p);unfold w1m root;rw [disjExtendImp];exact memberTail _ _ _ (memberHead _ _)

def cont (p:M):M:=macroNodeM (lit 1) (argA p) (argB p) (argC p) (base p) Z
noncomputable def exit (p i:M):M:=nodeM Z (argB p) (macroExpandM (principal p) i i (endWord p)) Z

theorem advanceRead (p i:M)(n:Nat)(hn:n<2)(h:stage p=lit n):advance p i=match n with | 0=>pairN Z (cont p) | _=>pairN O (exit p i):=by
  unfold advance stepPR
  have H:n=0∨n=1:=by omega
  rcases H with rfl|rfl
  · rw [stageBinaryAt p i 0 h _ _ rfl];unfold at2;rw [continueRead,Equations.proj,constE,Equations.zero];rfl
  · rw [stageBinaryAt p i 1 h _ _ rfl];unfold at2;rw [exitRead,macroExpandRead];simp only [oneE,Equations.proj];rfl

private theorem contFields (p:M):stage (cont p)=lit 1∧argA (cont p)=argA p∧argB (cont p)=argB p∧argC (cont p)=argC p∧base (cont p)=base p∧saved (cont p)=Z:=macroFields _ _ _ _ _ _
private theorem contRoot (p:M):root (cont p)=root p:=by obtain ⟨_,a,b,_,_,_⟩:=contFields p;unfold root Cm;rw [a,b]
private theorem contWord (p:M):w1m (cont p)=w1m p:=by unfold w1m;rw [contRoot,(contFields p).2.2.2.2.1]
private theorem contValid (p:M)(h:Valid p):Valid (cont p):=by
  obtain ⟨st,a,b,c,w,e⟩:=contFields p
  obtain ⟨_,r,hb,hf⟩:=(guardExact p).mp h
  apply (guardExact _).mpr;rw [st,a,b,w,contRoot]
  exact ⟨macroStageLt 1 2 (by decide),r,hb,hf⟩
private theorem contRank (p:M)(hs:stage p=lit 0):count (cont p)<ₚcount p:=by rw [countRead,countRead,(contFields p).1,contRoot,hs];exact macroCountStep _ _ _ (by decide) (by decide)
private theorem exitRank (p i:M)(hs:stage p=lit 1):countM (exit p i)<ₚcount p:=by
  unfold exit
  obtain ⟨ph,fo,_,_⟩:=nodeFields (Z:M) (argB p) (macroExpandM (principal p) i i (endWord p)) Z
  rw [countExact,ph,ite_eq_left rfl,fo,countRead,hs]
  exact macroCountExit _ _ _ (by decide) (sizeImpLeft _ _)

theorem localRule (p i:M)(h:Valid p):MacroLocal Valid endWord count rule advance (principal p) i p i:=by
  obtain ⟨n,hn,hs⟩:=belowLit 2 _ ((guardExact p).mp h).1
  have mem:=principalMember p h;have hr:=ruleRead p i
  have hvb:=((guardExact p).mp h).2.2.1
  have hf:=((guardExact p).mp h).2.2.2
  have H:n=0∨n=1:=by omega
  rcases H with rfl|rfl
  · have pe:principal p=rawPos (root p):=principalRead p 0 (by decide) hs
    have ee:endWord p=base p:=endRead p 0 (by decide) hs
    have nz:F (principalM (principal p) i)≠Z:=by rw [pe,root,principalImpPos,pv,fstPair];exact fun e=>by have t:=litInjective 2 0 e;contradiction
    apply macroContinueLocal _ _ _ _ _ _ _ _ _ (cont p) mem hr nz (advanceRead p i 0 (by decide) hs) (contValid _ h) _ (contRank p hs)
    have ew:endWord (cont p)=w1m (cont p):=endRead _ 1 (by decide) (contFields p).1
    rw [ew,contWord,pe,ee,root,expandDisj];rfl
  · have pe:principal p=rawPos (Cm p):=principalRead p 1 (by decide) hs
    have ee:endWord p=w1m p:=endRead p 1 (by decide) hs
    have nz:F (principalM (principal p) i)≠Z:=by rw [pe,Cm,principalAllPos,pv,fstPair];exact fun e=>by have t:=litInjective 3 0 e;contradiction
    let q:=exit p i
    have qh:identityAdmitted q:=by
      unfold q exit;rw [pe,Cm,ee,expandAllPos,quantExtendPos]
      have eq:instRaw (argA p) (argB p) i=argB p:=formSubAbsent _ _ _ hvb hf
      rw [eq]
      apply prefixIdentityValid _ _ hvb
      · exact memberHead _ _
      · unfold w1m root;rw [disjExtendImp];exact memberTail _ _ _ (memberHead _ _)
    exact macroExitLocal _ _ _ _ _ _ _ _ _ q mem hr nz (advanceRead p i 1 (by decide) hs) qh ((nodeFields _ _ _ _).2.2.1) (exitRank p i hs)
#print axioms localRule
end PALogic.Spec.PA.Signed.MacroPrefix.AllVacuous
