import OrdinalAnalysisAdaptersPAClockReflection436.SameBaseTrace
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.Packed.BoundedGuard Aperture.Code.BoundedReceiptGuard
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def sameGuard :BoundedReceiptGuard:=
  .both (goodCNF topP) (.both (goodCNF bottomP)
    (.either fundG (.either
      (.both composeG (.both (.equal baseP (one baseP leftP)) (.equal baseP (one baseP rightP))))
      prefixG)))
def sameAcceptPR :PR 1:=sameGuard.accepts
def sameAccept (p:M):Prop:=at1 sameAcceptPR p=O
theorem sameLocal (p:M):sameAccept p ↔
    validM (topM p)=O∧validM (bottomM p)=O∧
    ((tagM p=Z∧bottomM p=fundM (topM p) (baseM p))∨
     ((tagM p=O∧(leftM p<ₚp∧sameAccept (leftM p))∧(rightM p<ₚp∧sameAccept (rightM p))∧
       topM p=topM (leftM p)∧bottomM p=bottomM (rightM p)∧bottomM (leftM p)=topM (rightM p)∧
       baseM p=normMax (baseM (leftM p)) (baseM (rightM p)))∧
       baseM p=baseM (leftM p)∧baseM p=baseM (rightM p))∨
     (tagM p=lit 2∧(leftM p<ₚp∧sameAccept (leftM p))∧topM p=appendM (argM p) (topM (leftM p))∧
       bottomM p=appendM (argM p) (bottomM (leftM p))∧baseM p=baseM (leftM p))) := by
  change accepted sameGuard p=O↔_
  rw [acceptsLocalModel]
  simp only [sameGuard,goodCNF,fundG,composeG,prefixG,holdsM]
  unfold at1
  simp only [oneE,twoE,Equations.proj,constE,Equations.zero,fE,gE,normMaxExact,fundP,incE,pairE]
  rfl

def traceCorrectCheck :PR 1 :=
  eqIf (one sameAcceptPR (.proj 0)) (constant 1)
    (eqIf (one first (one tracePR (.proj 0))) (constant 1)
      (eqIf (three fundIterPR (one second (one tracePR (.proj 0))) topP baseP) bottomP (constant 1) .zero) .zero)
    (constant 1)
theorem traceCorrectCheckExact (p:M):at1 traceCorrectCheck p=O↔sameAccept p→traceCorrect p := by
  unfold traceCorrectCheck at1
  simp only [eqIfE',oneE,Equations.proj,constE,Equations.zero,fE,gE,threeE]
  change (if sameAccept p then if hasTrace p then if fundIter (traceLen p) (topM p) (baseM p)=bottomM p then O else Z else Z else O)=O↔_
  unfold traceCorrect
  by_cases a:sameAccept p <;> by_cases h:hasTrace p <;> by_cases eq:fundIter (traceLen p) (topM p) (baseM p)=bottomM p <;> simp [a,h,eq,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
/-- All finite same-base Fund/Compose/Prefix receipts yield an actual
primitive-recursively extracted finite fixed-parameter orbit witness,
in arbitrary PRA models. This does not include Omega or variable base. -/
theorem sameTraceCorrect (p:M)(h:sameAccept p):traceCorrect p := by
  have all:∀ q:M,at1 traceCorrectCheck q=O := by
    apply strongBool1
    intro q ih
    apply (traceCorrectCheckExact _).mpr
    intro h
    obtain ⟨_,_,rule⟩:=(sameLocal q).mp h
    rcases rule with fund|cmp|pre
    · exact fundTraceCorrect q fund.1 fund.2
    · obtain ⟨⟨t,⟨hl,al⟩,⟨hr,ar⟩,ht,hb,hm,_⟩,el,er⟩:=cmp
      exact composeTraceCorrect q t hl hr ((traceCorrectCheckExact _).mp (ih _ hl) al) ((traceCorrectCheckExact _).mp (ih _ hr) ar) el er ht hb hm
    · obtain ⟨t,⟨hl,al⟩,ht,hb,el⟩:=pre
      exact prefixTraceCorrect q t hl ((traceCorrectCheckExact _).mp (ih _ hl) al) el ht hb
  exact (traceCorrectCheckExact p).mp (all p) h
#print axioms sameTraceCorrect
end Aperture.PRA.LiteralDiagonal.StepDown
