import OrdinalAnalysisAdaptersPASchematic436.FixedTemplateCode
import OrdinalAnalysisAdaptersPAModel436.NumeralEqualityLogic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.Certificate.NumericalCheck
open L2Logic.L2 L2Logic.ACA0.Context
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

/-- Substitute a free variable in the high canonical namespace. In
particular the binder of a surrounding quantified template is above
all local binder labels; after specialization the local labels stay
unchanged and only the raw term environment changes. -/
theorem schemaSubHigh (a o x u:M)(p:PALogic.Spec.PA.Form)(E:Nat→M)
    (h:o ⊕ₚ schemaSize a (ofPA p)<ₚ x):
    at2 formSubPR (schemaNormEnv a o (ofPA p) E) (pairN x u)=
      schemaNormEnv a o (ofPA p) (fun i=>at2 termSubPR (E i) (pairN x u)) := by
  induction p generalizing E with
  | eq t v=>rw [ofPA,schemaNormEnv,schemaNormEnv,subAtom 0 _ _ _ (Or.inl rfl),termEnvMap,termEnvMap]
  | lt t v=>rw [ofPA,schemaNormEnv,schemaNormEnv,subAtom 1 _ _ _ (Or.inr rfl),termEnvMap,termEnvMap]
  | imp p q ih jh=>
    rw [ofPA,schemaSize] at h
    have hp:o⊕ₚ schemaSize a (ofPA p)<ₚ x:=ltOfLELT (leAddLeft o (leTrans (leParts _ _) (leStep _))) h
    have hq:o⊕ₚ schemaSize a (ofPA q)<ₚ x:=ltOfLELT (leAddLeft o (leTrans (leParts' _ _) (leStep _))) h
    rw [ofPA,schemaNormEnv,schemaNormEnv,subImp,ih E hp,jh E hq]
  | neg p ih=>
    rw [ofPA,schemaSize] at h
    have hp:o⊕ₚ schemaSize a (ofPA p)<ₚ x:=ltOfLELT (leAddLeft o (leStep _)) h
    rw [ofPA,schemaNormEnv,schemaNormEnv,subNeg,ih E hp]
  | all b p ih=>
    rw [ofPA,schemaSize] at h
    let y:=o⊕ₚ S (schemaSize a (ofPA p))
    have yn:x≠y:= (ltNe h).symm
    have hp:o⊕ₚ schemaSize a (ofPA p)<ₚ x:=ltOfLELT (leAddLeft o (leStep _)) h
    rw [ofPA,schemaNormEnv,schemaNormEnv]
    change at2 formSubPR (pairN (lit 5) (pairN y (schemaNormEnv a o (ofPA p) (envSet E b (pairN Z y))))) (pairN x u) = _
    rw [subAll,ite_eq_right yn,ih _ hp]
    congr 2
    apply congrArg (schemaNormEnv a o (ofPA p))
    funext i
    unfold envSet
    by_cases e:i=b
    · rw [ite_eq_left e,ite_eq_left e,subVar,ite_eq_right yn]
    · rw [ite_eq_right e,ite_eq_right e]

def substTermCode (x u t:PR k):PR k :=
  canonT (two termSubPR (raw t) (Aperture.Code.pair x (raw u)))

theorem substTermCodeRaw (x u t:PR k)(v:Fin k→M):
    G (eval (substTermCode x u t) v)=at2 termSubPR (G (eval t v)) (pairN (eval x v) (G (eval u v))) := by
  unfold substTermCode;rw [canonTE,sndPair,twoE,rawModel,pairE,rawModel]

theorem substTermCodeValid (x u t:PR k)(v:Fin k→M)(hu:VTerm (eval u v))(ht:VTerm (eval t v)):
    VTerm (eval (substTermCode x u t) v):=by
  unfold substTermCode
  rw [canonTE,canonTValid,twoE,rawModel,pairE,rawModel]
  exact termSubHeight _ _ ((vTermIff _).mp hu).2 _ ((vTermIff _).mp ht).2

theorem templateSubHigh (a:M)(o x u:PR k)(E:Nat→PR k)(p:PALogic.Spec.PA.Form)(v:Fin k→M)
    (he:∀ i,VTerm (eval (E i) v))(hu:VTerm (eval u v))
    (h:eval o v ⊕ₚ schemaSize a (ofPA p)<ₚ eval x v):
    eval (mkSubst (templateForm o E p) x u) v=
      eval (templateForm o (fun i=>substTermCode x u (E i)) p) v := by
  apply canonicalFormulaEq (validSubst _ _ _ v (templateFormValid _ _ _ he p) hu)
    (templateFormValid _ _ _ (fun i=>substTermCodeValid _ _ _ v hu (he i)) p)
  rw [rawSubst,templateFormRaw a,templateFormRaw a]
  change at2 formSubPR _ (pairN (eval x v) (G (eval u v)))=_
  rw [schemaSubHigh _ _ _ _ _ _ h]
  apply congrArg (schemaNormEnv a (eval o v) (ofPA p))
  funext i
  rw [substTermCodeRaw]
#print axioms schemaSubHigh
#print axioms templateSubHigh
end PALogic.Schematic.Numeric
