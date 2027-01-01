import OrdinalAnalysisAdaptersPAClockReflection436.SourceBinaryLogic
import OrdinalAnalysisAdaptersPAModel436.QuantifiedProofLogic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax (freePR)
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

/-- From an actual child proof under g ∧ U and the existential totality
of the update U, obtain g → p → E. The result E is the canonical
existential update/receipt conjunction, supplied by a checked
introduction implication. No witness is chosen by the compiler. -/
def existentialUpdateProof (y g p U B E child intro total:PR k):PR k:=
  let gp:=mkAnd g p
  let h:=mkAnd gp U
  let hg:=impChainProof h gp g (andLeftProof gp U) (andLeftProof g p)
  let hU:=andRightProof gp U
  let hp:=impChainProof h gp p (andLeftProof gp U) (andRightProof g p)
  let gu:=mkAnd g U
  let hgu:=ctxAndProof h g U hg hU
  let hB:=ctxApplyNested h gu p B hgu hp child
  let hUB:=ctxAndProof h U B hU hB
  let hE:=impChainProof h (mkAnd U B) E hUB intro
  let gpU:=curryProof gp U E hE
  let eliminate:=exCtxElim y gp U E gpU
  let gpE:=ctxMP gp (mkEx y U) E eliminate (weakenCode gp (mkEx y U) total)
  curryProof g p E gpE

theorem existentialUpdateProofValid (y g p U B E child intro total:PR k)(v:Fin k→M)
    (hg:VForm (eval g v))(hp:VForm (eval p v))(hu:VForm (eval U v))(hb:VForm (eval B v))(he:VForm (eval E v))
    (hyg:at2 freePR (G (eval g v)) (eval y v)=Z)
    (hyp:at2 freePR (G (eval p v)) (eval y v)=Z)
    (hye:at2 freePR (G (eval E v)) (eval y v)=Z)
    (hc:VProof (eval child v) (eval (mkImp (mkAnd g U) (mkImp p B)) v))
    (hi:VProof (eval intro v) (eval (mkImp (mkAnd U B) E) v))
    (ht:VProof (eval total v) (eval (mkEx y U) v)):
    VProof (eval (existentialUpdateProof y g p U B E child intro total) v)
      (eval (mkImp g (mkImp p E)) v):=by
  let gp:=mkAnd g p
  let h:=mkAnd gp U
  let gu:=mkAnd g U
  have hgp:=andCodeValid g p v hg hp
  have hh:=andCodeValid gp U v hgp hu
  have hgu:=andCodeValid g U v hg hu
  have hgpL:=andLeftValid gp U v hgp hu
  have hgpR:=andRightValid gp U v hgp hu
  have h_g:=impChainValid h gp g _ _ v hh hgp hg hgpL (andLeftValid g p v hg hp)
  have h_p:=impChainValid h gp p _ _ v hh hgp hp hgpL (andRightValid g p v hg hp)
  have h_gu:=ctxAndValid h g U _ _ v hh hg hu h_g hgpR
  have h_b:=ctxApplyNestedValid h gu p B _ _ child v hh hgu hp hb h_gu h_p hc
  have h_ub:=ctxAndValid h U B _ _ v hh hu hb hgpR h_b
  have h_e:=impChainValid h (mkAnd U B) E _ intro v hh (andCodeValid U B v hu hb) he h_ub hi
  have h_curry:=curryValid gp U E _ v hgp hu he h_e
  have hfree:at2 freePR (G (eval gp v)) (eval y v)=Z:=by
    unfold gp mkAnd
    rw [rawNeg,freeNeg,rawImp,freeImp,rawNeg,freeNeg,hyg,hyp,condZ]
  have elim:=exCtxElimValid y gp U E _ v hgp hu he hfree hye h_curry
  have hEx:=validEx y U v hu
  have h_total:=weakenValid gp (mkEx y U) total v hgp hEx ht
  exact curryValid g p E _ v hg hp he (ctxMPValid gp (mkEx y U) E _ _ v hgp hEx he elim h_total)

/-- Outer native existential elimination after introducing the canonical
receipt existential. This is used only with literal free-variable guards. -/
def existentialSourceProof (x g p E W c intro:PR k):PR k:=
  exCtxElim x g p W
    (let h:=mkAnd g p
     let hE:=ctxApplyNested h g p E (andLeftProof g p) (andRightProof g p) c
     curryProof g p W (impChainProof h E W hE intro))
theorem existentialSourceProofValid (x g p E W c intro:PR k)(v:Fin k→M)
    (hg:VForm (eval g v))(hp:VForm (eval p v))(he:VForm (eval E v))(hw:VForm (eval W v))
    (hfg:at2 freePR (G (eval g v)) (eval x v)=Z)
    (hfw:at2 freePR (G (eval W v)) (eval x v)=Z)
    (hc:VProof (eval c v) (eval (mkImp g (mkImp p E)) v))
    (hi:VProof (eval intro v) (eval (mkImp E W) v)):
    VProof (eval (existentialSourceProof x g p E W c intro) v)
      (eval (mkImp g (mkImp (mkEx x p) W)) v):=by
  let h:=mkAnd g p
  have hh:=andCodeValid g p v hg hp
  have hE:=ctxApplyNestedValid h g p E _ _ c v hh hg hp he
    (andLeftValid g p v hg hp) (andRightValid g p v hg hp) hc
  exact exCtxElimValid x g p W _ v hg hp hw hfg hfw
    (curryValid g p W _ v hg hp hw (impChainValid h E W _ intro v hh he hw hE hi))
#print axioms existentialUpdateProofValid
#print axioms existentialSourceProofValid
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
