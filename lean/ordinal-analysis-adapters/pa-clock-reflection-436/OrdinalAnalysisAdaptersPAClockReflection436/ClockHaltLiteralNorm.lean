import OrdinalAnalysisAdaptersPASchematic436.FixedPAInitial
import OrdinalAnalysisAdaptersPAClockReflection436.ClockMacroInstances
import OrdinalAnalysisAdaptersPAClockReflection436.ClockProofAtFinal

/-! Exact canonical normalization of original unshifted PA formulas and
the actual reflection-body sentence, including an arbitrary model numeral
substituted at the public free variable slot. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace OrdinalAnalysis.PAReflection.Source
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Schematic.Numeric
open L2Logic.PredicateMacro
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type} [Ops M] [Model M]
abbrev PAForm := PALogic.Spec.PA.Form
abbrev PATerm := PALogic.Spec.PA.Term
abbrev literalEnv : Nat→M := fun i=>pairN Z (lit i)
abbrev dummyRaw : M := pairN (lit 0) (pairN (pairN (lit 1) Z) (pairN (lit 1) Z))

theorem fixedFormHeight (p:PAForm):at1 formHeightPR (lit (formCode p):M)≠Z := by
  have h:=evalStandard (M:=M) formHeightPR (fun _=>formCode p)
  have e:(fun _:Fin 1=>(lit (formCode p):M))=push (lit (formCode p)) Fin.elim0:=by funext i;exact Fin.cases rfl (fun j=>j.elim0) i
  rw [e] at h
  change at1 formHeightPR (lit (formCode p))=lit (unary formHeightPR (formCode p)) at h
  rw [formHeightExact] at h
  rw [h]
  intro hz
  have h0:=litInjective _ 0 hz
  cases p <;> simp [formHeight] at h0

theorem literalFormNumeralNorm (o n:M)(x:Nat)(p:PAForm)
    (hx:(lit x:M)<ₚo)(hp:(lit (formCode p):M)<ₚo):
    at2 logicalAlphaRawPR (at2 formSubPR (lit (formCode p)) (pairN (lit x) (numTerm n))) o=
      schemaNormEnv (dummyRaw:M) o (L2Logic.L2.ofPA p) (envSet literalEnv x (numTerm n)) := by
  have hv:=fixedFormHeight (M:=M) p
  rw [logicalAlphaSubstitute _ _ _ hx (by rw [numeralHeight];exact Equations.nz _) _ hp hv
    (by rw [safeNumeral _ _ _ hv];exact Equations.nz _),fixedAlphaInitial (dummyRaw:M) o p hp]
  rw [schemaSubLowPA (dummyRaw:M) o (lit x) (numTerm n) p _ (leTrans (leStep _) hx)]
  apply congrArg (schemaNormEnv dummyRaw o (L2Logic.L2.ofPA p))
  funext i
  unfold literalEnv envSet
  rw [PALogic.Spec.PA.NumericSyntax.Model.subVar]
  by_cases e:i=x
  · subst i;rw [ite_eq_left rfl,ite_eq_left rfl]
  · rw [ite_eq_right e,ite_eq_right (fun h=>e (litInjective _ _ h).symm)]

#print axioms literalFormNumeralNorm
end OrdinalAnalysis.PAReflection.Source
