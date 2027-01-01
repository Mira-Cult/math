import OrdinalAnalysisAdaptersPASchematic436.SchemaAlphaGraph
import OrdinalAnalysisAdaptersPAModel436.PALogicalAlphaTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.Certificate.NumericalCheck
open L2Logic.L2 L2Logic.ACA0.Context
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local instance] Classical.propDecidable

theorem schemaSubLowPA (a o x u:M)(p:PALogic.Spec.PA.Form)(E:Nat→M)(h:x≤ₚ o):
    at2 formSubPR (schemaNormEnv a o (ofPA p) E) (pairN x u)=
      schemaNormEnv a o (ofPA p) (fun i=>at2 termSubPR (E i) (pairN x u)) := by
  induction p generalizing E with
  | eq t v=>rw [ofPA,schemaNormEnv,schemaNormEnv,subAtom 0 _ _ _ (Or.inl rfl),termEnvMap,termEnvMap]
  | lt t v=>rw [ofPA,schemaNormEnv,schemaNormEnv,subAtom 1 _ _ _ (Or.inr rfl),termEnvMap,termEnvMap]
  | imp p q ih jh=>rw [ofPA,schemaNormEnv,schemaNormEnv,subImp,ih E,jh E]
  | neg p ih=>rw [ofPA,schemaNormEnv,schemaNormEnv,subNeg,ih E]
  | all b p ih=>
    let y:=o⊕ₚ S (schemaSize a (ofPA p))
    have yn:x≠y:=ltNe (ltOfLELT h (nameAbove o _ (Equations.nz _)))
    rw [ofPA,schemaNormEnv,schemaNormEnv]
    change at2 formSubPR (pairN (lit 5) (pairN y (schemaNormEnv a o (ofPA p) (envSet E b (pairN Z y))))) (pairN x u)=_
    rw [subAll,ite_eq_right yn,ih]
    congr 2
    apply congrArg (schemaNormEnv a o (ofPA p))
    funext i
    unfold envSet
    by_cases e:i=b
    · rw [ite_eq_left e,ite_eq_left e,subVar,ite_eq_right yn]
    · rw [ite_eq_right e,ite_eq_right e]

theorem termEnvLit (t:NTerm):termEnv (fun i=>pairN Z (lit i:M)) t=lit (termCode t) := by
  induction t with
  | var x=>change pairN (lit 0) (lit x)=lit (Aperture.Batch.encode 0 x);rw [pairLit]
  | zero=>change pairN (lit 1) (lit 0)=lit (Aperture.Batch.encode 1 0);rw [pairLit]
  | succ t ih=>rw [termEnv,ih,pairLit];rfl
  | add t u ih jh=>rw [termEnv,ih,jh,pairLit,pairLit];rfl
  | mul t u ih jh=>rw [termEnv,ih,jh,pairLit,pairLit];rfl

theorem fixedSizeRaw (a:M)(p:PALogic.Spec.PA.Form):at1 logicalSizePR (lit (formCode p))=schemaSize a (ofPA p) := by
  induction p with
  | eq t u=>
    change at1 logicalSizePR (lit (Aperture.Batch.encode 0 (Aperture.Batch.encode (termCode t) (termCode u))))=_
    rw [←pairLit,←pairLit,logicalSizeAtom 0 _ _ (Or.inl rfl)];rfl
  | lt t u=>
    change at1 logicalSizePR (lit (Aperture.Batch.encode 1 (Aperture.Batch.encode (termCode t) (termCode u))))=_
    rw [←pairLit,←pairLit,logicalSizeAtom 1 _ _ (Or.inr rfl)];rfl
  | imp p q ih jh=>
    change at1 logicalSizePR (lit (Aperture.Batch.encode 3 (Aperture.Batch.encode (formCode p) (formCode q))))=_
    rw [←pairLit,←pairLit,logicalSizeImp,ih,jh];rfl
  | neg p ih=>
    change at1 logicalSizePR (lit (Aperture.Batch.encode 4 (formCode p)))=_
    rw [←pairLit,logicalSizeNeg,ih];rfl
  | all x p ih=>
    change at1 logicalSizePR (lit (Aperture.Batch.encode 5 (Aperture.Batch.encode x (formCode p))))=_
    rw [←pairLit,←pairLit,logicalSizeAll,ih];rfl

/-- The actual numeric alpha normalizer on fixed original PA source
syntax is exactly the common canonical template printer. -/
theorem fixedAlphaInitial (a o:M)(p:PALogic.Spec.PA.Form)(h:lit (formCode p)<ₚ o):
    at2 logicalAlphaRawPR (lit (formCode p)) o=
      schemaNormEnv a o (ofPA p) (fun i=>pairN Z (lit i)) := by
  induction p with
  | eq t u=>
    change at2 logicalAlphaRawPR (lit (Aperture.Batch.encode 0 (Aperture.Batch.encode (termCode t) (termCode u)))) o=_
    rw [←pairLit,←pairLit,logicalAlphaAtom 0 _ _ _ (Or.inl rfl),ofPA,schemaNormEnv,termEnvLit,termEnvLit]
  | lt t u=>
    change at2 logicalAlphaRawPR (lit (Aperture.Batch.encode 1 (Aperture.Batch.encode (termCode t) (termCode u)))) o=_
    rw [←pairLit,←pairLit,logicalAlphaAtom 1 _ _ _ (Or.inr rfl),ofPA,schemaNormEnv,termEnvLit,termEnvLit]
  | imp p q ih jh=>
    change at2 logicalAlphaRawPR (lit (Aperture.Batch.encode 3 (Aperture.Batch.encode (formCode p) (formCode q)))) o=_
    rw [←pairLit,←pairLit,logicalAlphaImp]
    change lit (Aperture.Batch.encode 3 (Aperture.Batch.encode (formCode p) (formCode q)))<ₚ o at h
    rw [←pairLit,←pairLit] at h
    have hp:lit (formCode p)<ₚ o:=ltOfLELT (leftNestedLE _ _ _) h
    have hq:lit (formCode q)<ₚ o:=ltOfLELT (rightNestedLE _ _ _) h
    rw [ih hp,jh hq];rfl
  | neg p ih=>
    change at2 logicalAlphaRawPR (lit (Aperture.Batch.encode 4 (formCode p))) o=_
    rw [←pairLit,logicalAlphaNeg]
    change lit (Aperture.Batch.encode 4 (formCode p))<ₚ o at h
    rw [←pairLit] at h
    rw [ih (ltOfLELT (sndSmall _ _) h)];rfl
  | all x p ih=>
    have hs:=fixedSizeRaw a (PALogic.Spec.PA.Form.all x p)
    change at1 logicalSizePR (lit (Aperture.Batch.encode 5 (Aperture.Batch.encode x (formCode p))))=schemaSize a (ofPA (.all x p)) at hs
    rw [←pairLit,←pairLit,ofPA,schemaSize] at hs
    change lit (Aperture.Batch.encode 5 (Aperture.Batch.encode x (formCode p)))<ₚ o at h
    rw [←pairLit,←pairLit] at h
    have hx:lit x<ₚ o:=ltOfLELT (leftNestedLE _ _ _) h
    have hp:lit (formCode p)<ₚ o:=ltOfLELT (rightNestedLE _ _ _) h
    change at2 logicalAlphaRawPR (lit (Aperture.Batch.encode 5 (Aperture.Batch.encode x (formCode p)))) o=_
    rw [←pairLit,←pairLit,logicalAlphaAll,hs,ih hp,ofPA,schemaNormEnv]
    let y:=o⊕ₚ S (schemaSize a (ofPA p))
    change pairN (lit 5) (pairN y (at2 formSubPR (schemaNormEnv a o (ofPA p) (fun i=>pairN Z (lit i))) (pairN (lit x) (pairN Z y))))=_
    rw [schemaSubLowPA a o (lit x) (pairN Z y) p _ (leTrans (leStep _) hx)]
    congr 2
    apply congrArg (schemaNormEnv a o (ofPA p))
    funext i
    unfold envSet
    by_cases e:i=x
    · rw [e,ite_eq_left rfl,subVar,ite_eq_left rfl]
    · rw [ite_eq_right e,subVar,ite_eq_right (fun hh=>e (litInjective _ _ hh.symm))]
#print axioms fixedAlphaInitial
end PALogic.Schematic.Numeric
