import OrdinalAnalysisAdaptersPAClockReflection436.PairedIdentityRank
import OrdinalAnalysisAdaptersPAModel436.PAModelSubCommuteAbsent
import OrdinalAnalysisAdaptersPAClockReflection436.SourceTermSubstitution
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.PairedIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] formSubPR termSubPR formHeightPR termHeightPR logicalSizePR
/-- Explicit witness that two formula codes differ only by replacing a
single variable by closed terms with identical numerical evaluations.
The two replacement codes need not be syntactically equal. -/
structure MateData (M:Type) where
  body:M
  name:M
  termPos:M
  termNeg:M

def MateData.Valid (d:MateData M):Prop:=
  at1 formHeightPR d.body≠Z∧at1 termHeightPR d.termPos≠Z∧at1 termHeightPR d.termNeg≠Z∧
  (∀y,at2 varPR d.termPos y=Z)∧(∀y,at2 varPR d.termNeg y=Z)∧
  (∀e,at2 termEvalPR d.termPos e=at2 termEvalPR d.termNeg e)

def MateData.pos (d:MateData M):M:=substN d.body d.name d.termPos
def MateData.neg (d:MateData M):M:=substN d.body d.name d.termNeg
def MateData.withBody (d:MateData M)(b:M):MateData M:={d with body:=b}
def MateData.swap (d:MateData M):MateData M:={d with termPos:=d.termNeg,termNeg:=d.termPos}

theorem MateData.withBodyValid (d:MateData M)(h:d.Valid)(b:M)(hb:at1 formHeightPR b≠Z):(d.withBody b).Valid:=
  ⟨hb,h.2⟩
theorem MateData.swapValid (d:MateData M)(h:d.Valid):d.swap.Valid:=
  ⟨h.1,h.2.2.1,h.2.1,h.2.2.2.2.1,h.2.2.2.1,fun e=>(h.2.2.2.2.2 e).symm⟩
theorem MateData.positiveValid (d:MateData M)(h:d.Valid):at1 formHeightPR d.pos≠Z:=formSubHeight _ _ h.2.1 _ h.1
theorem MateData.negativeValid (d:MateData M)(h:d.Valid):at1 formHeightPR d.neg≠Z:=formSubHeight _ _ h.2.2.1 _ h.1
theorem MateData.sizePos (d:MateData M)(h:d.Valid):at1 logicalSizePR d.pos=at1 logicalSizePR d.body:=logicalSizeSub _ _ _ h.1
theorem MateData.sizeNeg (d:MateData M)(h:d.Valid):at1 logicalSizePR d.neg=at1 logicalSizePR d.body:=logicalSizeSub _ _ _ h.1

theorem mateImp (d:MateData M)(a b:M)(h:d.body=impN a b):
    d.pos=impN (d.withBody a).pos (d.withBody b).pos ∧
    d.neg=impN (d.withBody a).neg (d.withBody b).neg:=by
  unfold MateData.pos MateData.neg MateData.withBody substN
  rw [h,subImp,subImp];exact ⟨rfl,rfl⟩

theorem mateNeg (d:MateData M)(a:M)(h:d.body=negN a):
    d.pos=negN (d.withBody a).pos ∧d.neg=negN (d.withBody a).neg:=by
  unfold MateData.pos MateData.neg MateData.withBody substN
  rw [h,subNeg,subNeg];exact ⟨rfl,rfl⟩

/-- Actual branch witness; shadowed names reset both terms to the
common numeral. Other binders move through the two closed substitutions
using the original checked numerical substitution commutation. -/
noncomputable def MateData.quantChild (d:MateData M)(y a i:M):MateData M:=
  if d.name=y then ⟨a,y,at1 numeralRaw i,at1 numeralRaw i⟩
  else d.withBody (instRaw y a i)

theorem quantChildValid (d:MateData M)(h:d.Valid)(y a i:M)(hb:d.body=allN y a):(d.quantChild y a i).Valid:=by
  have ha:at1 formHeightPR a≠Z:=by have v:=h.1;rw [hb,formAll] at v;exact (uPos _).mp v
  unfold MateData.quantChild
  by_cases e:d.name=y
  · rw [ite_eq_left e];refine ⟨ha,?_,?_,numeralNoVar i,numeralNoVar i,fun _=>rfl⟩ <;> rw [numeralHeight] <;> exact Equations.nz _
  · rw [ite_eq_right e];exact d.withBodyValid h _ (principalAllBranchValid y a i ha)

theorem mateAll (d:MateData M)(y a:M)(h:d.body=allN y a):
    d.pos=allN y (if d.name=y then a else (d.withBody a).pos)∧
    d.neg=allN y (if d.name=y then a else (d.withBody a).neg):=by
  unfold MateData.pos MateData.neg MateData.withBody substN
  rw [h,subAll,subAll]
  by_cases e:d.name=y <;> simp [e,allN]

theorem mateAllChild (d:MateData M)(h:d.Valid)(y a i:M)(hb:d.body=allN y a):
    instRaw y (if d.name=y then a else (d.withBody a).pos) i=(d.quantChild y a i).pos ∧
    instRaw y (if d.name=y then a else (d.withBody a).neg) i=(d.quantChild y a i).neg:=by
  have ha:at1 formHeightPR a≠Z:=by have v:=h.1;rw [hb,formAll] at v;exact (uPos _).mp v
  unfold MateData.quantChild
  by_cases e:d.name=y
  · simp only [e,ite_true];exact ⟨rfl,rfl⟩
  · simp only [e,ite_false]
    unfold instRaw MateData.pos MateData.neg MateData.withBody substN
    have hn:at1 termHeightPR (at1 numeralRaw i)≠Z:=by rw [numeralHeight];exact Equations.nz _
    exact ⟨formSubCommuteAbsent _ _ _ _ e h.2.1 hn (h.2.2.2.1 y) (numeralNoVar i _) a ha,
      formSubCommuteAbsent _ _ _ _ e h.2.2.1 hn (h.2.2.2.2.1 y) (numeralNoVar i _) a ha⟩

/-- Terminal literal equality for the actual numerical source atom,
from the original term substitution/evaluation theorem in arbitrary
PRA models. This works also when the replacements are not numerals. -/
theorem mateAtomTruth (d:MateData M)(h:d.Valid)(k:Nat)(a b e:M)(hk:k=0∨k=1)(hb:d.body=pairN (lit k) (pairN a b)):
    atomTruth d.pos e↔atomTruth d.neg e:=by
  have hv:=h.1;rw [hb,formAtom _ _ k hk] at hv
  obtain ⟨ha,hb'⟩:=(bPos _ _).mp hv
  unfold MateData.pos MateData.neg substN
  rw [hb,subAtom k _ _ _ hk,subAtom k _ _ _ hk]
  have ea:=termEvalSub d.name d.termPos e a ha
  have eb:=termEvalSub d.name d.termPos e b hb'
  have e'a:=termEvalSub d.name d.termNeg e a ha
  have e'b:=termEvalSub d.name d.termNeg e b hb'
  rw [h.2.2.2.2.2 e] at ea eb
  rcases hk with rfl|rfl
  · rw [show (lit 0:M)=Z from rfl,atomEqExact,atomEqExact,ea,eb,e'a,e'b]
  · rw [show (lit 1:M)=O from rfl,atomLtExact,atomLtExact,ea,eb,e'a,e'b]
#print axioms mateAllChild
#print axioms mateAtomTruth
end PALogic.Spec.PA.Signed.PairedIdentity
