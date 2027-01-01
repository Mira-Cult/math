import OrdinalAnalysisAdaptersPAClockReflection436.GroundedMacroEntry
import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedIdentityRank
import OrdinalAnalysisAdaptersPAClockReflection436.ResourceTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.MacroPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] logicalSizePR rows

/-- A uniform reserve on numerical logical size, computed from the
already existing original proof-checker row operation on raw codes
≤d. It is only a resource estimate, not a proof search or ordinal
notation generator. Includes malformed codes harmlessly. -/
def sourceRowSizePR :PR 1:=one logicalSizePR (one second rows)
def sourceRowSize (d:M):M:=at1 sourceRowSizePR d
theorem sourceRowSizeExact (d:M):sourceRowSize d=at1 logicalSizePR (G (at1 rows d)):=by unfold sourceRowSize sourceRowSizePR at1;rw [oneE,oneE,gE];rfl

def sourceSizeBoundPR :PR 1:=.recN (one sourceRowSizePR .zero)
  (normMaxPR (.proj 0) (one sourceRowSizePR (inc (.proj 1))))
def sourceSizeBound (d:M):M:=at1 sourceSizeBoundPR d
theorem sourceSizeZero :sourceSizeBound (Z:M)=sourceRowSize Z:=by unfold sourceSizeBound sourceSizeBoundPR at1;rw [Equations.recZ,oneE,Equations.zero];rfl
theorem sourceSizeSucc (d:M):sourceSizeBound (S d)=normMax (sourceSizeBound d) (sourceRowSize (S d)):=by
  unfold sourceSizeBound sourceSizeBoundPR at1
  rw [Equations.recS,normMaxExact,oneE,incE,Equations.proj,Equations.proj];rfl

theorem sourceSizeUpper (x:M):∀ d:M,x≤ₚd→sourceRowSize x≤ₚsourceSizeBound d:=by
  apply Model.induction (fun d:M=>x≤ₚd→sourceRowSize x≤ₚsourceSizeBound d) (by unfold sourceRowSize sourceSizeBound LEq;pra_matrix)
  · intro h
    have e:x=Z:=by rcases ltOrEq h with l|e;exact False.elim (noSuccZ _ l);exact e
    rw [e,sourceSizeZero];exact leR _
  · intro d ih h
    rw [sourceSizeSucc]
    rcases ltOrEq h with l|e
    · have l':x≤ₚd:=lePred l
      exact leTrans (ih l') ((normMaxLe _ _ _).mp (leR _)).1
    · rw [e];exact ((normMaxLe _ _ _).mp (leR _)).2

theorem sourceLogicalSize (d f e D:M)(h:VProof d f)(hd:G d≤ₚD):
    at1 logicalSizePR (ground (G f) e)≤ₚsourceSizeBound D:=by
  obtain ⟨_,hr,hf⟩:=proofRead h
  have v:=((vFormIff _).mp hf).2
  have q:=sourceSizeUpper (G d) D hd
  rw [sourceRowSizeExact,hr,sndPair] at q
  unfold ground;rw [groundRangeSize _ _ v]
  exact q

def widthBudgetPR :PR 1:=
  let u:=sourceSizeBoundPR
  add (inc (add u u)) (constant 6)
def widthBudget (d:M):M:=at1 widthBudgetPR d
theorem widthBudgetExact (d:M):widthBudget d=S (sourceSizeBound d⊕ₚsourceSizeBound d)⊕ₚlit 6:=by unfold widthBudget widthBudgetPR at1;simp only [addE,incE,constE];rfl
def crossBudgetPR :PR 1:=inc (triplePR widthBudgetPR)
def crossBudget (d:M):M:=at1 crossBudgetPR d
theorem crossBudgetExact (d:M):crossBudget d=S (triple (widthBudget d)):=by unfold crossBudget crossBudgetPR at1;rw [incE,tripleExact];rfl

theorem boundCount (a D:M)(h:at1 logicalSizePR a≤ₚsourceSizeBound D):
    macroCountM a Z≤ₚwidthBudget D:=by
  rw [macroCountM,widthBudgetExact,show (Z:M)=lit 0 from rfl,litSub]
  have e:at1 logicalSizePR a⊕ₚat1 logicalSizePR a≤ₚsourceSizeBound D⊕ₚsourceSizeBound D:=leTrans (leAddRight h _) (leAddLeft _ h)
  exact leAddRight (leSucc e) _

theorem scaledReserve (a D c:M)(h:at1 logicalSizePR a≤ₚsourceSizeBound D)(pay:crossBudget D≤ₚc):
    S (triple (macroCountM a Z))≤ₚc:=by rw [crossBudgetExact] at pay;exact leTrans (leSucc (tripleMono (boundCount a D h))) pay

#print axioms sourceLogicalSize
#print axioms scaledReserve
end PALogic.Spec.PA.Signed.MacroPrefix
