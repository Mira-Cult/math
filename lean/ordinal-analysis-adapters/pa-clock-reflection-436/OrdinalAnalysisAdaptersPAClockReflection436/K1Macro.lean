import OrdinalAnalysisAdaptersPAClockReflection436.RawMacroPropositional
import OrdinalAnalysisAdaptersPAClockReflection436.K1AcceptedIngress
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.MacroPrefix.K1
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def B :PR 1:=PALogic.Spec.PA.Certificate.NumericalCheck.imp bP aP
def rootPR :PR 1:=PALogic.Spec.PA.Certificate.NumericalCheck.imp aP B
def w1 :PR 1:=two disjExtendPR rootPR baseP
def endPR :PR 1:=stageUnary [(0,baseP),(1,w1)]
def principalPR :PR 1:=stageUnary [(0,positivePR rootPR),(1,positivePR B)]
def rulePR :PR 2:=macroRuleView (one principalPR (.proj 0)) .zero (.proj 1)
def stepPR :PR 2:=
  let p:=PR.proj (0:Fin 2)
  let i:=PR.proj (1:Fin 2)
  let w:=macroExpand (one principalPR p) .zero i (one endPR p)
  stageBinary [(0,continueMacro p (constant 1) .zero),(1,exitIdentity (one aP p) w)]
def countPR :PR 1:=macroCountCode rootPR stageP
def guardPR :PR 1:=validFieldsCode rootPR [aP,bP] 2 (constant 1)

def Bm (p:M):M:=impN (argB p) (argA p)
def root (p:M):M:=impN (argA p) (Bm p)
def w1m (p:M):M:=disjExtend (root p) (base p)
theorem rootRead (p:M):at1 rootPR p=root p:=by unfold rootPR B root Bm at1;simp only [PALogic.Spec.PA.Certificate.NumericalCheck.imp,binModel,taggedModel,pairE,constE];rfl
private theorem BRead (p:M):at1 B p=Bm p:=by unfold B Bm at1;simp only [PALogic.Spec.PA.Certificate.NumericalCheck.imp,binModel,taggedModel,pairE,constE];rfl
private theorem w1Read (p:M):at1 w1 p=w1m p:=by unfold w1 at1;rw [twoE];change disjExtend (at1 rootPR p) (base p)=_;rw [rootRead];rfl
def endWord (p:M):M:=at1 endPR p
def principal (p:M):M:=at1 principalPR p
def rule (p i:M):M:=at2 rulePR p i
def advance (p i:M):M:=at2 stepPR p i
def count (p:M):M:=at1 countPR p
def Valid (p:M):Prop:=at1 guardPR p=O
theorem guardExact (p:M):Valid p↔stage p<ₚlit 2∧member (rawPos (root p)) (base p)∧at1 formHeightPR (argA p)≠Z∧at1 formHeightPR (argB p)≠Z:=by
  unfold Valid guardPR;rw [validFieldsRead,rootRead]
  constructor
  · intro h;exact ⟨h.1,h.2.1,h.2.2.2 aP (by simp),h.2.2.2 bP (by simp)⟩
  · intro h;refine ⟨h.1,h.2.1,by unfold at1;rw [constE];exact Equations.nz _,?_⟩
    intro f hf;simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · exact h.2.2.1
    · exact h.2.2.2
theorem countRead (p:M):count p=macroCountM (root p) (stage p):=by unfold count countPR at1;rw [macroCountRead];change macroCountM (at1 rootPR p) (stage p)=_;rw [rootRead]

theorem endRead (p:M)(n:Nat)(hn:n<2)(h:stage p=lit n):endWord p=match n with |0=>base p |_=>w1m p:=by
  unfold endWord endPR
  have H:n=0∨n=1:=by omega
  rcases H with rfl|rfl
  · rw [stageUnaryAt p 0 h _ baseP rfl];rfl
  · rw [stageUnaryAt p 1 h _ w1 rfl,w1Read];rfl
theorem principalRead (p:M)(n:Nat)(hn:n<2)(h:stage p=lit n):principal p=match n with |0=>rawPos (root p) |_=>rawPos (Bm p):=by
  unfold principal principalPR
  have H:n=0∨n=1:=by omega
  rcases H with rfl|rfl
  · rw [stageUnaryAt p 0 h _ (positivePR rootPR) rfl];unfold positivePR at1;rw [pairE,Equations.zero];change rawPos (at1 rootPR p)=_;rw [rootRead];rfl
  · rw [stageUnaryAt p 1 h _ (positivePR B) rfl];unfold positivePR at1;rw [pairE,Equations.zero];change rawPos (at1 B p)=_;rw [BRead];rfl
theorem ruleRead (p i:M):rule p i=macroRuleViewM (principal p) Z i:=by unfold rule rulePR at2;rw [macroRuleViewRead,oneE,Equations.proj,Equations.proj,Equations.zero];rfl
theorem principalMember (p:M)(h:Valid p):member (principal p) (endWord p):=by
  obtain ⟨n,hn,hs⟩:=belowLit 2 _ ((guardExact p).mp h).1
  rw [principalRead p n hn hs,endRead p n hn hs]
  have H:n=0∨n=1:=by omega
  rcases H with rfl|rfl
  · exact ((guardExact p).mp h).2.1
  · change member (rawPos (Bm p)) (w1m p);unfold w1m root;rw [disjExtendImp];exact memberTail _ _ _ (memberHead _ _)

def cont (p:M):M:=macroNodeM (lit 1) (argA p) (argB p) (argC p) (base p) Z
noncomputable def exit (p i:M):M:=nodeM Z (argA p) (macroExpandM (principal p) Z i (endWord p)) Z
theorem advanceRead (p i:M)(n:Nat)(hn:n<2)(hs:stage p=lit n):advance p i=match n with |0=>pairN Z (cont p) |_=>pairN O (exit p i):=by
  unfold advance stepPR
  have H:n=0∨n=1:=by omega
  rcases H with rfl|rfl
  · rw [stageBinaryAt p i 0 hs _ _ rfl];unfold at2;rw [continueRead,Equations.proj,constE,Equations.zero];rfl
  · rw [stageBinaryAt p i 1 hs _ _ rfl];unfold at2;rw [exitRead,macroExpandRead];simp only [oneE,Equations.proj,Equations.zero];rfl
private theorem contFields (p:M):stage (cont p)=lit 1∧argA (cont p)=argA p∧argB (cont p)=argB p∧argC (cont p)=argC p∧base (cont p)=base p∧saved (cont p)=Z:=macroFields _ _ _ _ _ _
private theorem contRoot (p:M):root (cont p)=root p:=by obtain ⟨_,a,b,_,_,_⟩:=contFields p;unfold root Bm;rw [a,b]
private theorem contWord (p:M):w1m (cont p)=w1m p:=by unfold w1m;rw [contRoot,(contFields p).2.2.2.2.1]
private theorem contValid (p:M)(h:Valid p):Valid (cont p):=by
  obtain ⟨st,a,b,c,w,e⟩:=contFields p
  obtain ⟨_,r,ha,hb⟩:=(guardExact p).mp h
  apply (guardExact _).mpr;rw [st,a,b,w,contRoot];exact ⟨macroStageLt 1 2 (by decide),r,ha,hb⟩
private theorem contRank (p:M)(hs:stage p=lit 0):count (cont p)<ₚcount p:=by rw [countRead,countRead,(contFields p).1,contRoot,hs];exact macroCountStep _ _ _ (by decide) (by decide)
private theorem exitRank (p i:M)(hs:stage p=lit 1):countM (exit p i)<ₚcount p:=by
  unfold exit
  obtain ⟨ph,fo,_,_⟩:=nodeFields (Z:M) (argA p) (macroExpandM (principal p) Z i (endWord p)) Z
  rw [countExact,ph,ite_eq_left rfl,fo,countRead,hs];exact macroCountExit _ _ _ (by decide) (sizeImpLeft _ _)

theorem localRule (p i:M)(h:Valid p):MacroLocal Valid endWord count rule advance (principal p) Z p i:=by
  obtain ⟨n,hn,hs⟩:=belowLit 2 _ ((guardExact p).mp h).1
  have mem:=principalMember p h;have hr:=ruleRead p i
  have hva:=((guardExact p).mp h).2.2.1
  have H:n=0∨n=1:=by omega
  rcases H with rfl|rfl
  · have pe:principal p=rawPos (root p):=principalRead p 0 (by decide) hs
    have ee:endWord p=base p:=endRead p 0 (by decide) hs
    have nz:F (PALogic.Spec.PA.Signed.principalM (principal p) Z)≠Z:=by rw [pe,root,principalImpPos,pv,fstPair];exact nonzeroLit 2 (by decide)
    apply macroContinueLocal _ _ _ _ _ _ _ _ _ (cont p) mem hr nz (advanceRead p i 0 (by decide) hs) (contValid _ h) _ (contRank p hs)
    have ew:endWord (cont p)=w1m (cont p):=endRead _ 1 (by decide) (contFields p).1
    rw [ew,contWord,pe,ee,root,expandDisj];rfl
  · have pe:principal p=rawPos (Bm p):=principalRead p 1 (by decide) hs
    have ee:endWord p=w1m p:=endRead p 1 (by decide) hs
    have nz:F (PALogic.Spec.PA.Signed.principalM (principal p) Z)≠Z:=by rw [pe,Bm,principalImpPos,pv,fstPair];exact nonzeroLit 2 (by decide)
    let q:=exit p i
    have qh:identityAdmitted q:=by
      unfold q exit;rw [pe,Bm,ee,expandDisj,disjExtendImp]
      apply prefixIdentityValid _ _ hva
      · exact memberTail _ _ _ (memberHead _ _)
      · unfold w1m root;rw [disjExtendImp]
        exact memberTail _ _ _ (memberTail _ _ _ (memberHead _ _))
    exact macroExitLocal _ _ _ _ _ _ _ _ _ q mem hr nz (advanceRead p i 1 (by decide) hs) qh ((nodeFields _ _ _ _).2.2.1) (exitRank p i hs)

def family :RawFamily:=⟨guardPR,endPR,countPR,principalPR,.zero,rulePR,stepPR,constant 1⟩
theorem tagExact (p i:M)(h:Valid p):family.tagM p i=lit 8:=by
  obtain ⟨n,hn,hs⟩:=belowLit 2 _ ((guardExact p).mp h).1
  change F (rule p i)=_
  rw [ruleRead,RawFamily.viewTag]
  have H:n=0∨n=1:=by omega
  rcases H with rfl|rfl
  · have pe:principal p=rawPos (root p):=principalRead p 0 (by decide) hs
    rw [pe,root,principalImpPos,pv,fstPair,ite_eq_left rfl]
  · have pe:principal p=rawPos (Bm p):=principalRead p 1 (by decide) hs
    rw [pe,Bm,principalImpPos,pv,fstPair,ite_eq_left rfl]

theorem law :Law family M where
  localRule:=by intro p i h;have r:=localRule p i h;change MacroLocal Valid endWord count rule advance (principal p) (at2 PR.zero p i) p i;unfold at2;rw [Equations.zero];exact r
  tags:=by intro p i h;exact .inr (.inr (.inr (.inr (tagExact p i h))))
  allWitness:=by intro p i h t;rw [tagExact p i h] at t;exact False.elim (litNe 8 3 (by decide) t)
  exMarker:=by intro p i r h _ t;rw [tagExact p i h] at t;exact False.elim (litNe 8 4 (by decide) t)
  nextMarker:=by intro p i r _ _ _;exact constantMarked _ rfl _ _
  exitZero:=by
    intro p i h t
    obtain ⟨n,hn,hs⟩:=belowLit 2 _ ((guardExact p).mp h).1
    change F (advance p i)=O at t
    change Identity.phM (G (advance p i))=Z∧Identity.replyM (G (advance p i))=Z
    have H:n=0∨n=1:=by omega
    rcases H with rfl|rfl
    · have e:advance p i=pairN Z (cont p):=advanceRead p i 0 (by decide) hs
      rw [e,fstPair] at t;exact False.elim (Equations.nz _ t.symm)
    · have e:advance p i=pairN O (exit p i):=advanceRead p i 1 (by decide) hs
      rw [e,sndPair,exit];exact ⟨(nodeFields _ _ _ _).1,(nodeFields _ _ _ _).2.2.2⟩
  countRoom:=by intro p h;change (lit 2:M)≤ₚcount p;rw [countRead];exact macroCountRoom _ _ (leTrans ((guardExact p).mp h).1 (macroLitLe 2 6 (by decide)))

def entryPR :PR 3:=macroNode .zero (one lP groundRootPR) (one lP (one rP groundRootPR)) .zero (.proj 2) .zero
theorem entryExact (f e w a b:M)(h:ground (G f) e=impN a (impN b a)):
    at3 entryPR f e w=macroNodeM Z a b Z w Z:=by
  unfold entryPR at3
  simp only [macroNodeRead,leftRead,rightRead,Equations.proj,Equations.zero]
  change macroNodeM Z (rawL (at3 groundRootPR f e w)) (rawL (rawR (at3 groundRootPR f e w))) Z w Z=_
  simp only [groundRootRead,h,leftImp,rightImp]

theorem groundedShape (d f e:M)(h:VProof d f)(tag:F (G d)=lit 2):
    ∃a b:M,at1 formHeightPR a≠Z∧at1 formHeightPR b≠Z∧ground (G f) e=impN a (impN b a):=by
  obtain ⟨p,q,hp,hq,eq⟩:=acceptedK1Read d f h tag
  have hp':= ((vFormIff p).mp hp).2
  have hq':= ((vFormIff q).mp hq).2
  refine ⟨ground (G p) e,ground (G q) e,groundRangeValid _ _ hp' _,groundRangeValid _ _ hq' _,?_⟩
  have hv:at1 formHeightPR (impN (G q) (G p))≠Z:=by rw [impN,formImp];exact (bPos _ _).mpr ⟨hq',hp'⟩
  rw [eq,groundImp _ _ e hp' hv,groundImp _ _ e hq' hp']

theorem entryValid (d f e w:M)(h:VProof d f)(tag:F (G d)=lit 2)(hm:member (rawPos (ground (G f) e)) w):
    let p:=at3 entryPR f e w
    Valid p∧endWord p=w∧principal p=rawPos (ground (G f) e):=by
  obtain ⟨a,b,ha,hb,eq⟩:=groundedShape d f e h tag
  dsimp only;rw [entryExact f e w a b eq]
  let p:=macroNodeM Z a b Z w Z
  obtain ⟨st,ea,eb,ec,ew,es⟩:=macroFields (Z:M) a b Z w Z
  have rr:root p=ground (G f) e:=by unfold root Bm;rw [ea,eb,eq]
  refine ⟨(guardExact _).mpr ?_,?_,?_⟩
  · rw [st,rr,ew,ea,eb];exact ⟨macroStageLt 0 2 (by decide),hm,ha,hb⟩
  · have ee:endWord p=base p:=endRead p 0 (by decide) st
    exact ee.trans ew
  · have pe:principal p=rawPos (root p):=principalRead p 0 (by decide) st
    rw [pe,rr]
#print axioms localRule
#print axioms law
#print axioms entryValid
end PALogic.Spec.PA.Signed.MacroPrefix.K1
