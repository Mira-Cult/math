import OrdinalAnalysisAdaptersPAClockReflection436.SourceExistsLogic
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax (freePR)
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

/-- Prefix the closed raw-code graph proof to the update/receipt pair,
then introduce its actual canonical existential binder. -/
def familyEnvIntro (S U B E cs intro:PR k):PR k:=
  let h:=mkAnd U B
  let SA:=mkAnd S h
  impChainProof h SA E (ctxAndProof h S h (weakenCode h S cs) (identityCode h)) intro
theorem familyEnvIntroValid (S U B E cs intro:PR k)(v:Fin k→M)
    (hs:VForm (eval S v))(hu:VForm (eval U v))(hb:VForm (eval B v))(he:VForm (eval E v))
    (hc:VProof (eval cs v) (eval S v))
    (hi:VProof (eval intro v) (eval (mkImp (mkAnd S (mkAnd U B)) E) v)):
    VProof (eval (familyEnvIntro S U B E cs intro) v) (eval (mkImp (mkAnd U B) E) v):=by
  let h:=mkAnd U B
  have hh:=andCodeValid U B v hu hb
  exact impChainValid h (mkAnd S h) E _ intro v hh (andCodeValid S h v hs hh) he
    (ctxAndValid h S h _ _ v hh hs hh (weakenValid h S cs v hh hs hc) (identityCodeValid h v hh)) hi

/-- Initial environment existence removes the actual pack graph
assumption. The temporary top assumption is discharged by reflexivity. -/
def familyBodyToEnv (a U g p B E packCtx child intro total:PR k):PR k:=
  let top:PR k:=mkEq mkZero mkZero
  let h:=mkAnd top U
  let hg:=impChainProof h U g (andRightProof top U) packCtx
  let child':=impChainProof h g (mkImp p B) hg child
  let c:=existentialUpdateProof a top p U B E child' intro total
  mpProof top (mkImp p E) c (eqReflProof mkZero)
theorem familyBodyToEnvValid (a U g p B E packCtx child intro total:PR k)(v:Fin k→M)
    (hu:VForm (eval U v))(hg:VForm (eval g v))(hp:VForm (eval p v))(hb:VForm (eval B v))(he:VForm (eval E v))
    (hpa:at2 freePR (G (eval p v)) (eval a v)=Z)(hea:at2 freePR (G (eval E v)) (eval a v)=Z)
    (hctx:VProof (eval packCtx v) (eval (mkImp U g) v))
    (hc:VProof (eval child v) (eval (mkImp g (mkImp p B)) v))
    (hi:VProof (eval intro v) (eval (mkImp (mkAnd U B) E) v))
    (ht:VProof (eval total v) (eval (mkEx a U) v)):
    VProof (eval (familyBodyToEnv a U g p B E packCtx child intro total) v)
      (eval (mkImp p E) v):=by
  let top:PR k:=mkEq mkZero mkZero
  let h:=mkAnd top U
  have htop:=validEq (mkZero:PR k) mkZero v (validZero _) (validZero _)
  have hh:=andCodeValid top U v htop hu
  have htopFree:at2 freePR (G (eval top v)) (eval a v)=Z:=by
    unfold top;rw [rawEq,rawZero,freeAtom _ _ _ _ (Or.inl rfl),varZero,condZ]
  have h_g:=impChainValid h U g _ packCtx v hh hu hg (andRightValid top U v htop hu) hctx
  have h_child:=impChainValid h g (mkImp p B) _ child v hh hg (validImp _ _ _ hp hb) h_g hc
  have hC:=existentialUpdateProofValid a top p U B E _ intro total v htop hp hu hb he htopFree hpa hea h_child hi ht
  exact mpProofValid _ _ _ _ v hC (eqReflProofValid _ _ (validZero _)) (validImp _ _ _ hp he)
#print axioms familyBodyToEnvValid
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
