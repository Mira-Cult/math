import OrdinalAnalysisAdaptersPAClockReflection436.DirectLawCertificates
import OrdinalAnalysisAdaptersPAClockReflection436.PositionalTermLaw
import OrdinalAnalysisAdaptersPAClockReflection436.SourceWitnessFormula
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open PALogic.Schematic.Numeric L2Logic.DirectGraph
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open L2Logic.PredicateMacro (Arg)
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local instance] Classical.propDecidable
attribute [local irreducible] graphTemplate directLawInstance

/-- A syntax-only accepted receipt yields an actual source PA witness
of the raw syntax proposition. It does not assume a true body or any
truth-evaluation receipt. -/
def syntaxReceiptFlag:PR 2:=
  let r:PR 2:=.proj 0
  let q:PR 2:=.proj 1
  eqIf (one checkPR r) (constant 1)
    (eqIf (one (mode I) r) .zero (eqIf (one (form I) r) q (constant 1) .zero) .zero) .zero

theorem syntaxReceiptFlagExact (r q:M):
    at2 syntaxReceiptFlag r q=O ↔ acceptedM r ∧ at1 (mode I) r=Z ∧ at1 (form I) r=q := by
  unfold syntaxReceiptFlag at2
  simp only [eqIfE',oneE,Equations.proj,constE,Equations.zero]
  change (if at1 checkPR r=O then if at1 (mode I) r=Z then if at1 (form I) r=q then O else Z else Z else Z)=O ↔ _
  unfold acceptedM
  by_cases h:at1 checkPR r=O <;> by_cases h1:at1 (mode I) r=Z <;> by_cases h2:at1 (form I) r=q <;>
    simp only [h,h1,h2,ite_true,ite_false,true_and,false_and,and_true,and_false,not_false_eq_true,iff_true,iff_false,eq_self,show (Z:M)≠O from Ne.symm (Equations.nz _)]

def syntaxFromReceiptBody:GraphMacro 2:=
  .imp (twoG syntaxReceiptFlag (.var 0) (.var 1) (.succ .zero)) (rawDirect false (.var 1) .zero)

theorem syntaxFromReceiptLawValid : holds (M:=M) (closeG 2 syntaxFromReceiptBody) Fin.elim0 := by
  rw [closeHolds]
  intro a
  unfold syntaxFromReceiptBody holds
  rw [holdsTwo,rawDirectExact]
  simp only [Arg.val]
  intro h
  obtain ⟨ha,hm,hf⟩:=(syntaxReceiptFlagExact _ _).mp h
  exact ⟨a 0,ha,hm,hf,fun e=>by cases e⟩

theorem syntaxFromReceiptDerives : PALogic.Spec.PA.Derives (positionalLaw syntaxFromReceiptBody):=
  positionalFromClosed _ (fun _ _ _ _ _=>syntaxFromReceiptLawValid)

def syntaxReceiptFormula (o r q:PR k):PR k:=
  graphTemplate syntaxReceiptFlag o (args2 (numeralAt r) (numeralAt q)) (mkSucc mkZero)

theorem syntaxFromReceiptParity (o r q:PR k):
    template o syntaxFromReceiptBody (args2 (numeralAt r) (numeralAt q))=
      mkImp (syntaxReceiptFormula o r q) (rawWitnessCode false o q mkZero) := by
  simp only [syntaxFromReceiptBody,template,twoG,argTemplate,args2,syntaxReceiptFormula,rawWitnessCode,rawDirect,exG,andG,mkAnd,oneG]
  congr 1 <;> congr 1 <;> congr 1
  all_goals funext j;refine Fin.cases ?_ (fun q=>?_) j <;> first | rfl | exact q.elim0 | exact Fin.cases rfl (fun z=>z.elim0) q

def syntaxReceiptProof (d:GraphProofData syntaxReceiptFlag)(cert:Nat)(o r q:PR k):PR k:=
  let p:=syntaxReceiptFormula o r q
  let z:=rawWitnessCode false o q mkZero
  let law:=directLawInstance syntaxFromReceiptBody cert o (args2 (numeralAt r) (numeralAt q))
  mpProof p z law (d.compile k o (args2 r q))

theorem syntaxReceiptProofValid (d:GraphProofData syntaxReceiptFlag)(cert:Nat)(o r q:PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))
    (hc:test checkedPR cert (encodeFormula (positionalLaw syntaxFromReceiptBody))=1)
    (hbound:lit (formCode (positionalLaw syntaxFromReceiptBody))<ₚeval o v)
    (ha:acceptedM (eval r v))(hm:at1 (mode I) (eval r v)=Z)(hf:at1 (form I) (eval r v)=eval q v):
    VProof (eval (syntaxReceiptProof d cert o r q) v) (eval (rawWitnessCode false o q mkZero) v) := by
  let xs:=args2 (numeralAt r) (numeralAt q)
  have hx:∀ i,LowTerm o (xs i) v:=by intro i;exact Fin.cases (lowNumeral _ _ _) (fun _=>lowNumeral _ _ _) i
  have law:=directLawInstanceValid syntaxFromReceiptBody cert o xs v hc hbound hx
  unfold xs at law
  rw [syntaxFromReceiptParity] at law
  have h:=d.compileValid hd k o (args2 r q) v hb
  have eq:eval (graphValueCode syntaxReceiptFlag o (args2 r q)) v=eval (syntaxReceiptFormula o r q) v:=by
    unfold graphValueCode graphNumeral syntaxReceiptFormula
    apply graphTemplateCongr _ _ _ _ _ _ _ _ (fun _=>numeralAtValid _ _) (fun i=>by refine Fin.cases (numeralAtValid _ _) (fun _=>numeralAtValid _ _) i)
      (numeralAtValid _ _) (validSucc _ _ (validZero _))
    · intro i;refine Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>z.elim0) j) i
    · apply canonicalTermEq (numeralAtValid _ _) (validSucc _ _ (validZero _))
      rw [numeralAtRaw,Equations.comp,rawSucc,rawZero]
      have e:(fun i=>eval (args2 r q i) v)=push (eval r v) (push (eval q v) Fin.elim0):=by funext i;refine Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>z.elim0) j) i
      rw [e]
      change at1 numeralRaw (at2 syntaxReceiptFlag (eval r v) (eval q v))=_
      rw [(syntaxReceiptFlagExact _ _).mpr ⟨ha,hm,hf⟩];change at1 numeralRaw (S Z)=_;rw [numeralRawSucc,numeralRawZero]
    · rfl
  rw [eq] at h
  exact mpProofValid _ _ _ _ v law h (rawWitnessCodeValid false o q mkZero v (validZero _))
#print axioms syntaxReceiptProofValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
