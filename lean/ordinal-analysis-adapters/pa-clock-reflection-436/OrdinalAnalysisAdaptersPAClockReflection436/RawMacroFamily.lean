import OrdinalAnalysisAdaptersPAClockReflection436.GroundedMacroEntry
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.MacroPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
/-- One finite raw source family with literal PR components, including
a separate resource-marker guard for stored universal replies. -/
structure RawFamily where
  guard : PR 1
  endWord : PR 1
  count : PR 1
  principal : PR 1
  witness : PR 2
  rule : PR 2
  step : PR 2
  marker : PR 2

namespace RawFamily
def valid (f:RawFamily)(p:M):Prop:=at1 f.guard p=O
def marked (f:RawFamily)(p r:M):Prop:=at2 f.marker p r=O
def endM (f:RawFamily)(p:M):M:=at1 f.endWord p
def countM (f:RawFamily)(p:M):M:=at1 f.count p
def principalM (f:RawFamily)(p:M):M:=at1 f.principal p
def witnessM (f:RawFamily)(p i:M):M:=at2 f.witness p i
def ruleM (f:RawFamily)(p i:M):M:=at2 f.rule p i
def stepM (f:RawFamily)(p i:M):M:=at2 f.step p i
def tagM (f:RawFamily)(p i:M):M:=F (ruleM f p i)
abbrev absent (i:M):M:=pairN (lit 3) i
def updateRosterPR (f:RawFamily) :PR 3:=
  eqIf (one first (two f.rule (.proj 0) (.proj 1))) (constant 3)
    (Identity.prepend (absentPR (.proj 1)) (.proj 2)) (.proj 2)
noncomputable def updateRoster (f:RawFamily)(p i r:M):M:=if tagM f p i=lit 3 then consN (absent i) r else r
theorem updateRead (f:RawFamily)(p i r:M):at3 (updateRosterPR f) p i r=updateRoster f p i r:=by
  unfold updateRosterPR updateRoster at3 tagM ruleM
  simp only [eqIfE',oneE,twoE,fE,constE,Identity.prepend,absentPR,incE,pairE,Equations.proj];rfl

/-- Exact laws needed by the generic proper wrapper. All four concrete
finite macro grammars below instantiate this law; no semantic premise
will be added to the final selected proof compiler. -/
structure Law (f:RawFamily) (M:Type) [Ops M] [Model M] :Prop where
  localRule : ∀ p i:M, f.valid p→MacroLocal f.valid f.endM f.countM f.ruleM f.stepM (f.principalM p) (f.witnessM p i) p i
  tags : ∀ p i:M, f.valid p→f.tagM p i=O∨f.tagM p i=lit 3∨f.tagM p i=lit 4∨f.tagM p i=lit 5∨f.tagM p i=lit 8
  allWitness : ∀ p i:M, f.valid p→f.tagM p i=lit 3→f.witnessM p i=i
  exMarker : ∀ p i r:M, f.valid p→f.marked p r→f.tagM p i=lit 4→member (absent (f.witnessM p i)) r
  nextMarker : ∀ p i r:M, f.valid p→f.marked p r→F (f.stepM p i)=Z→
    f.marked (G (f.stepM p i)) (f.updateRoster p i r)
  exitZero : ∀ p i:M, f.valid p→F (f.stepM p i)=O→Identity.phM (G (f.stepM p i))=Z∧Identity.replyM (G (f.stepM p i))=Z
  countRoom : ∀ p:M, f.valid p→(lit 2:M)≤ₚf.countM p

def k2 :RawFamily:=⟨K2.guardPR,K2.endPR,K2.countPR,K2.principalPR,.zero,K2.rulePR,K2.stepPR,constant 1⟩
def k3 :RawFamily:=⟨K3.guardPR,K3.endPR,K3.countPR,K3.principalPR,.zero,K3.rulePR,K3.stepPR,constant 1⟩
def allDistMarker :PR 2:=
  let p:PR 2:=.proj 0
  let ck:=two memberPR' (absentPR (one saveP p)) (.proj 1)
  eqIf (one stageP p) (constant 3) ck (eqIf (one stageP p) (constant 4) ck (constant 1))
def allDist :RawFamily:=⟨AllDist.guardPR,AllDist.endPR,AllDist.countPR,AllDist.principalPR,AllDist.witnessPR,AllDist.rulePR,AllDist.stepPR,allDistMarker⟩
def allVacuous :RawFamily:=⟨AllVacuous.guardPR,AllVacuous.endPR,AllVacuous.countPR,AllVacuous.principalPR,.proj 1,AllVacuous.rulePR,AllVacuous.stepPR,constant 1⟩

theorem constantMarked (m:RawFamily)(h:m.marker=constant 1)(p r:M):m.marked p r:=by unfold marked at2;rw [h,constE];rfl
theorem allDistMarked (p r:M):allDist.marked p r↔(stage p=lit 3∨stage p=lit 4)→member (absent (saved p)) r:=by
  unfold marked allDist allDistMarker at2
  simp only [eqIfE',oneE,twoE,constE,Equations.proj,absentPR,pairE]
  change (if stage p=lit 3 then at2 memberPR' (absent (saved p)) r else
    if stage p=lit 4 then at2 memberPR' (absent (saved p)) r else O)=O↔_
  by_cases h3:stage p=lit 3 <;> by_cases h4:stage p=lit 4 <;> simp [h3,h4,member]

theorem viewTag (a n i:M):F (macroRuleViewM a n i)=if F (PALogic.Spec.PA.Signed.principalM a n)=lit 2 then lit 8 else F (PALogic.Spec.PA.Signed.principalM a n):=by
  unfold macroRuleViewM;dsimp only;rw [fstPair]
theorem viewPrincipal (a n i:M):F (G (macroRuleViewM a n i))=a:=by unfold macroRuleViewM;dsimp only;rw [sndPair,fstPair]
theorem viewWitness (a n i:M):F (G (G (macroRuleViewM a n i)))=n:=by unfold macroRuleViewM;dsimp only;rw [sndPair,sndPair,fstPair]
theorem viewBranch (a n i:M):G (G (G (macroRuleViewM a n i)))=if F (PALogic.Spec.PA.Signed.principalM a n)=O then if i=Z then F (G (PALogic.Spec.PA.Signed.principalM a n)) else G (G (PALogic.Spec.PA.Signed.principalM a n)) else F (G (PALogic.Spec.PA.Signed.principalM a n)):=by unfold macroRuleViewM;dsimp only;rw [sndPair,sndPair,sndPair]

/-- Raw finite rank room is independent of numerical term magnitudes. -/
theorem macroCountRoom (root s:M)(h:s<ₚlit 6):(lit 2:M)≤ₚmacroCountM root s:=by
  obtain ⟨n,hn,hs⟩:=belowLit 6 s h
  rw [hs,macroCountM,litSub]
  let a:=at1 logicalSizePR root⊕ₚat1 logicalSizePR root
  have h1:(lit 1:M)≤ₚS a:=leSucc (leZ _)
  have h2:(lit 1:M)≤ₚlit (6-n):=macroLitLe _ _ (by omega)
  have h3:(lit 1:M)⊕ₚlit 1≤ₚS a⊕ₚlit (6-n):=leTrans (leAddRight h1 _) (leAddLeft _ h2)
  change (lit 2:M)≤ₚS a⊕ₚlit (6-n)
  have e:(lit 1:M)⊕ₚlit 1=lit 2:=by change S Z⊕ₚS Z=S (S Z);rw [addS,addZ]
  rwa [e] at h3

#print axioms allDistMarked
#print axioms macroCountRoom
end RawFamily
end PALogic.Spec.PA.Signed.MacroPrefix
