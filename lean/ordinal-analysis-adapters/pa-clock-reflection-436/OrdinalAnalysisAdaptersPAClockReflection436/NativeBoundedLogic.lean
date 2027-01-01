import OrdinalAnalysisAdaptersPAClockReflection436.AtomProofInputs
import OrdinalAnalysisAdaptersPAModel436.PASafeNumeralsModel
import OrdinalAnalysisAdaptersPAModel436.PAModelSubSelf
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric PALogic.PRRepresentation
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax (formHeightPR varPR)
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

theorem ltGraphBackClosed:(L2Logic.L2.ofPA ltGraphBackLaw).freeNumVars=[]:=by
  unfold ltGraphBackLaw
  apply finiteCloseClosed
  intro i hi
  unfold ltGraphBackBody at hi
  simp only [PALogic.Spec.PA.Form.freeVars,List.mem_append] at hi
  rcases hi with h|h
  · unfold atomGraphBody at h
    obtain ⟨j,hj⟩:=graphMacroScope _ (fun i=>.var i.val) i (by rw [←eraseExact,L2Logic.ofPA_freeNumVars];exact h)
    simp [PALogic.Spec.PA.Term.vars] at hj
    rw [hj];exact j.isLt
  · simp [atomNative,PALogic.Spec.PA.Form.freeVars,PALogic.Spec.PA.Term.vars] at h; omega

theorem ltGraphBackTemplateEq (o:PR k)(E:Nat→PR k)(v:Fin k→M)(he:∀ i,VTerm (eval (E i) v)):
    eval (templateForm o E ltGraphBackBody) v=
      eval (mkImp (template o (atomTruthG (n:=2) true false (.var 0) (.var 1)) (fun i=>E i.val))
        (mkLt (E 0) (E 1))) v:=by
  have h:=templateEq (atomTruthG (n:=2) true false (.var 0) (.var 1)) (fun i=>.var i.val) o
    (fun i=>E i.val) E v (fun i=>he i.val) he (fun i=>rfl)
  unfold ltGraphBackBody
  simp only [templateForm,atomGraphBody]
  apply canonicalFormulaEq (validImp _ _ _ (templateFormValid _ _ _ he _) (templateFormValid _ _ _ he _))
    (validImp _ _ _ (templateValid _ _ _ _ (fun i=>he i.val)) (validLt _ _ _ (he 0) (he 1)))
  rw [rawImp,rawImp,←h]
  rfl

def ltGraphBackProof (cert:Nat)(o u w:PR k):PR k:=positionalTermProof ltGraphBackBody cert o (args2 u w)
theorem ltGraphBackProofValid (cert:Nat)(o u w:PR k)(v:Fin k→M)
    (hc:test checkedPR cert (encodeFormula ltGraphBackLaw)=1)(hb:lit (formCode ltGraphBackLaw)<ₚeval o v)
    (hu:LowTerm o u v)(hw:LowTerm o w v):
    VProof (eval (ltGraphBackProof cert o u w) v)
      (eval (mkImp (atomTruthCode true false o u w) (mkLt u w)) v):=by
  let xs:=args2 u w
  have hx:∀i,LowTerm o (xs i) v:=by intro i;exact Fin.cases hu (fun _=>hw) i
  have h:=positionalTermProofValid ltGraphBackBody cert o xs v hc ltGraphBackClosed hb hx
  rw [ltGraphBackTemplateEq _ _ _ (termPosEnvValid xs v (fun i=>(hx i).1))] at h
  have eq0:termPosEnv xs 0=u:=rfl
  have eq1:termPosEnv xs 1=w:=rfl
  rw [eq0,eq1] at h
  have eq:(fun i:Fin 2=>termPosEnv xs i.val)=args2 u w:=by funext i;refine Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>z.elim0) j) i
  rw [eq] at h
  exact h

/-- Native universal specialization at its very same source variable.
The actual original capture checker and canonical substitution both
accept this operation on arbitrary model syntax, not just standard data. -/
theorem nativeAllSelfValid (x p:PR k)(v:Fin k→M)(hp:VForm (eval p v)):
    VProof (eval (allElimProof x (mkVar x) p) v) (eval (mkImp (mkAll x p) p) v):=by
  have hs:at2 safePR (Aperture.PRA.Packed.G (eval p v)) (pairN (eval x v) (Aperture.PRA.Packed.G (eval (mkVar x) v)))≠Z:=by
    rw [safeSelf _ _ _ (fun y hne=>by rw [rawVar,varN];change at2 varPR (pairN Z (eval x v)) y=Z;rw [varVar,ite_eq_right hne]) ((vFormIff _).mp hp).2]
    exact Equations.nz _
  have h:=allElimProofValid x (mkVar x) p v (validVar _ _) hp hs
  have eq:eval (mkSubst p x (mkVar x)) v=eval p v:=by
    apply canonicalFormulaEq (validSubst _ _ _ v hp (validVar _ _)) hp
    rw [rawSubst,rawVar,varN]
    change at2 formSubPR (Aperture.PRA.Packed.G (eval p v)) (pairN (eval x v) (pairN Z (eval x v)))=_
    exact formSelf _ _ ((vFormIff _).mp hp).2
  rw [impCodeCongr v rfl eq] at h
  exact h
#print axioms ltGraphBackProofValid
#print axioms nativeAllSelfValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
