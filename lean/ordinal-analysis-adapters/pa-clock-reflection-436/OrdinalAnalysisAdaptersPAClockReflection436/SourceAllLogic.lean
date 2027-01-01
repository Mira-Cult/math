import OrdinalAnalysisAdaptersPAClockReflection436.SourceExistsLogic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax (freePR)
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

/-- Pointwise bounded witness proof: specialize the actual native all
formula P, convert the direct graph bound L to the native bound N,
and use the recursively provided source implication g→p→E. Finally
generalize on the native variable and use the actual canonical all
renaming proof. -/
def boundedWitnessProof (x g P L N p E W cE inst back ren:PR k):PR k:=
  let h:=mkAnd g P
  let hL:=mkAnd h L
  let hh:=andLeftProof h L
  let hl:=andRightProof h L
  let hg:=impChainProof hL h g hh (andLeftProof g P)
  let hP:=impChainProof hL h P hh (andRightProof g P)
  let hN:=impChainProof hL L N hl back
  let hNP:=impChainProof hL P (mkImp N p) hP inst
  let hp:=ctxMP hL N p hNP hN
  let hE:=ctxApplyNested hL g p E hg hp cE
  let hLE:=curryProof h L E hE
  let hall:=allCtxProof x h (mkImp L E) hLE
  impChainProof h (mkAll x (mkImp L E)) W hall ren

theorem boundedWitnessProofValid (x g P L N p E W cE inst back ren:PR k)(v:Fin k→M)
    (hg:VForm (eval g v))(hP:VForm (eval P v))(hL:VForm (eval L v))(hN:VForm (eval N v))
    (hp:VForm (eval p v))(hE:VForm (eval E v))(hw:VForm (eval W v))
    (hfg:at2 freePR (G (eval g v)) (eval x v)=Z)
    (hfP:at2 freePR (G (eval P v)) (eval x v)=Z)
    (hc:VProof (eval cE v) (eval (mkImp g (mkImp p E)) v))
    (hi:VProof (eval inst v) (eval (mkImp P (mkImp N p)) v))
    (hb:VProof (eval back v) (eval (mkImp L N) v))
    (hr:VProof (eval ren v) (eval (mkImp (mkAll x (mkImp L E)) W) v)):
    VProof (eval (boundedWitnessProof x g P L N p E W cE inst back ren) v) (eval (mkImp (mkAnd g P) W) v):=by
  let h:=mkAnd g P
  let hL':=mkAnd h L
  have hh:=andCodeValid g P v hg hP
  have hhL:=andCodeValid h L v hh hL
  have hleft:=andLeftValid h L v hh hL
  have hright:=andRightValid h L v hh hL
  have h_g:=impChainValid hL' h g _ _ v hhL hh hg hleft (andLeftValid g P v hg hP)
  have h_P:=impChainValid hL' h P _ _ v hhL hh hP hleft (andRightValid g P v hg hP)
  have h_N:=impChainValid hL' L N _ back v hhL hL hN hright hb
  have h_NP:=impChainValid hL' P (mkImp N p) _ inst v hhL hP (validImp _ _ _ hN hp) h_P hi
  have h_p:=ctxMPValid hL' N p _ _ v hhL hN hp h_NP h_N
  have h_e:=ctxApplyNestedValid hL' g p E _ _ cE v hhL hg hp hE h_g h_p hc
  have h_le:=curryValid h L E _ v hh hL hE h_e
  have hfree:at2 freePR (G (eval h v)) (eval x v)=Z:=by
    unfold h mkAnd
    rw [rawNeg,freeNeg,rawImp,freeImp,rawNeg,freeNeg,hfg,hfP,condZ]
  have h_all:=allCtxValid x h (mkImp L E) _ v hh (validImp _ _ _ hL hE) hfree h_le
  exact impChainValid h (mkAll x (mkImp L E)) W _ ren v hh
    (validAll _ _ _ (validImp _ _ _ hL hE)) hw h_all hr
#print axioms boundedWitnessProofValid
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
