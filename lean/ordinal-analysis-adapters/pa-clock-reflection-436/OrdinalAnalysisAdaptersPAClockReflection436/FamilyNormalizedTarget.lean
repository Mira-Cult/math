import OrdinalAnalysisAdaptersPAClockReflection436.FamilyLawParity
import OrdinalAnalysisAdaptersPAClockReflection436.TemplateInstantiation
import OrdinalAnalysisAdaptersPAClockReflection436.ClockHaltLiteralNorm

/-! Literal agreement between the original receipt reflection target and
the canonical normalized direct family compiler. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax (formHeightPR formValidPR formSubPR formCode)
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open Aperture.Graded.ArrowFloor.Candidate (args3)
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
/-- The direct graph macro contains no set atoms or set quantifiers;
its erasure is exactly inverted by the original PA embedding. -/
theorem graphCompilePAExact {n:Nat} (r:GraphMacro n) (ts:Fin n→PALogic.Spec.PA.Term):
    L2Logic.L2.ofPA (L2Logic.PAOnly.erase (compile r ts))=compile r ts:=by
  induction r with
  | graph p args out=>simp only [compile,L2Logic.ACA0.Context.graph,L2Logic.PAOnly.eraseOfPA]
  | imp p q ih jh=>simp only [compile,L2Logic.PAOnly.erase,L2Logic.L2.ofPA,ih,jh]
  | neg p ih=>simp only [compile,L2Logic.PAOnly.erase,L2Logic.L2.ofPA,ih]
  | all p ih=>simp only [compile,L2Logic.PAOnly.erase,L2Logic.L2.ofPA,ih]

theorem familyNormalizedTarget (o f:PR k)(v:Fin k→M)
    (ho:lit (formCode templatePA)<ₚeval o v)(h0:Z<ₚeval o v):
    eval (normalizedFamily o f) v=eval (logicalAlphaNormForm o (one templateCodePR f)) v:=by
  have hv:=templateValid (ofRelation receiptFamily) o (familyArgs f) v (fun _=>numeralAtValid _ _)
  have htarget:VForm (eval (one templateCodePR f) v):=by rw [oneE];exact targetCodeValid _
  apply canonicalFormulaEq hv (logicalAlphaNormValid _ _ _ htarget)
  rw [logicalAlphaNormRead,oneE]
  have raw: Aperture.PRA.Packed.G (at1 templateCodePR (eval f v))=
    at2 formSubPR (lit (formCode templatePA)) (pairN Z (at1 numeralRaw (eval f v))):=by
    unfold templateCodePR at1
    rw [pairE,sndPair]
    change at1 instanceRawPR (eval f v)=_
    unfold instanceRawPR at1
    rw [twoE,pairE,constE,constE]
    change at2 formSubPR (lit (formCode templatePA)) (pairN Z (at1 numRawPR (eval f v)))=_
    rw [numRawModel];rfl
  rw [raw]
  have norm:=OrdinalAnalysis.PAReflection.Source.literalFormNumeralNorm (eval o v) (eval f v) 0 templatePA h0 ho
  change at2 logicalAlphaRawPR (at2 formSubPR (lit (formCode templatePA)) (pairN Z (at1 numeralRaw (eval f v)))) (eval o v)=_ at norm
  rw [norm]
  unfold canonFN
  rw [sndPair]
  let ts:Fin 1→PALogic.Spec.PA.Term:=fun _=>.var 0
  let E:Nat→M:=fun _=>at1 numeralRaw (eval f v)
  rw [templateRaw _ _ _ _ (OrdinalAnalysis.PAReflection.Source.dummyRaw:M) ts E (by intro i;rw [familyArgs,numeralAtRaw];rfl)]
  have eq:compile (ofRelation receiptFamily) ts=L2Logic.L2.ofPA templatePA:=by
    change compile (ofRelation receiptFamily) ts=
      L2Logic.L2.ofPA (L2Logic.PAOnly.erase (receiptFamily.compile ts))
    rw [←familyConsequentExact ts,graphCompilePAExact]
  rw [←eq]
  -- Only the literal free formula-code argument is used. Dummy names
  -- on absent variables cannot affect the canonical normalized output.
  apply schemaNormCongr
  intro j hj
  have h:j=0:=by
    obtain ⟨i,hi⟩:=graphMacroScope (ofRelation receiptFamily) ts j hj
    simpa [ts,PALogic.Spec.PA.Term.vars] using hi
  subst j
  unfold E OrdinalAnalysis.PAReflection.Source.literalEnv OrdinalAnalysis.PAReflection.Source.numTerm envSet
  rw [ite_eq_left rfl]
#print axioms familyNormalizedTarget
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
