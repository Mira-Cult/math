import OrdinalAnalysisAdaptersPAClockReflection436.TermSubstitutionIngress
import OrdinalAnalysisAdaptersPAClockReflection436.SourceMPGenInversion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.PairedIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.WordIndex
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M] {k:Nat}
attribute [local instance] Classical.propDecidable
/-- Read an actual original proof leaf field directly from its packed
raw proof payload. Used by both source term substitution rules. -/
def sourceArg (d:PR k)(n:Nat):PR k:=one (sourceFieldPR n) d
def sourceArgM (d:M)(n:Nat):M:=at2 wordGetDPR (lit n) (G (G d))
theorem sourceArgRead (d:PR k)(n:Nat)(v:Fin k→M):eval (sourceArg d n) v=sourceArgM (eval d v) n:=by unfold sourceArg sourceArgM sourceFieldPR;rw [oneE];unfold at1;simp only [twoE,constE,oneE,gE];rfl

def sourceRawArg (d:PR k)(n:Nat):PR k:=one second (sourceArg d n)
theorem sourceRawArgRead (d:PR k)(n:Nat)(v:Fin k→M):eval (sourceRawArg d n) v=G (sourceArgM (eval d v) n):=by unfold sourceRawArg;rw [oneE,gE,sourceArgRead]

def allElimSourceProgram (d w e:PR k):PR k:=allElimPrefixCore (sourceArg d 0) (sourceRawArg d 2) (sourceRawArg d 1) w e

theorem allElimSourceProgramValid (d f w e:PR k)(v:Fin k→M)(h:VProof (eval d v) (eval f v))
    (tag:F (G (eval d v))=lit 7)(hc:at1 termClosedPR (eval (sourceRawArg d 1) v)=O):
    ∃ mate:MateData M,mate.Realizes (eval (allElimSourceProgram d w e) v):=by
  obtain ⟨x,t,p,fields,ht,hp,hs,fr⟩:=acceptedAllElimRead _ _ h tag
  have pt:eval (sourceRawArg d 1) v=G t:=by rw [sourceRawArgRead,sourceArgM,fields,wordGet];rfl
  have pp:eval (sourceRawArg d 2) v=G p:=by rw [sourceRawArgRead,sourceArgM,fields,wordGet];rfl
  have hv:at1 termHeightPR (G t)≠Z:=((vTermIff _).mp ht).2
  have cv:∀i:M,at2 varPR (G t) i=Z:=(termClosedExact _ hv).mp (pt ▸ hc)
  unfold allElimSourceProgram
  exact allElimPrefixCoreValid _ _ _ _ _ _ (pp.symm ▸ ((vFormIff _).mp hp).2) (pt.symm ▸ hv) (pt.symm ▸ cv)

/-- Exact original accepted seed ingress for tag 7 whenever its
term field passes the literal closed-term guard. Grounding arbitrary
source free names is handled by the separate grounding transformer. -/
def allElimAcceptedPR :PR 5:=
  let d:=PR.proj (0:Fin 5)
  let f:=PR.proj (1:Fin 5)
  let m:=PR.proj (2:Fin 5)
  let k:=PR.proj (3:Fin 5)
  let s:=.comp Preproof.seedPR (Fin.cases d (Fin.cases f (Fin.cases m (fun _=>k))))
  allElimSourceProgram d (one Preproof.endP s) (.proj 4)

/-- The seed's real disjunction and negative universal principals are
present. This is the actual accepted source premise, not its truth. -/
theorem acceptedAllElimSeedRules (d f m k:M)(h:VProof d f)(tag:F (G d)=lit 7):
    ∃ x t p:M, G (G d)=word [x,t,p] ∧
      let s:=Preproof.at4 Preproof.seedPR d f m k
      member (rawPos (impN (allN x (G p)) (substN (G p) x (G t)))) (Preproof.endM s)∧
      member (rawNeg (allN x (G p))) (disjExtend (impN (allN x (G p)) (substN (G p) x (G t))) (Preproof.endM s)):=by
  obtain ⟨x,t,p,fields,ht,hp,hs,fr⟩:=acceptedAllElimRead d f h tag
  refine ⟨x,t,p,fields,allElimPrefixRules _ _ _ _ ?_⟩
  rw [(Preproof.seedFields d f m k).1,fr];exact memberHead _ _

/-- Equality-substitution dispatcher from the original proof fields. -/
def eqSubstSourceProgram (d w e:PR k):PR k:=eqSubstDispatch (sourceArg d 0) (sourceRawArg d 3) (sourceRawArg d 1) (sourceRawArg d 2) w e

theorem eqSubstSourceProgramValid (d f w e:PR k)(v:Fin k→M)(h:VProof (eval d v) (eval f v))
    (tag:F (G (eval d v))=lit 9)(hc:at1 termClosedPR (eval (sourceRawArg d 1) v)=O)(hc':at1 termClosedPR (eval (sourceRawArg d 2) v)=O):
    let z:=eval (eqSubstSourceProgram d w e) v
    (F z=O∧∃ mate:MateData M,mate.Realizes (G z))∨
    (F z=Z∧member (F (G z)) (G (G z))∧F (G z)=rawNeg (eqN (eval (sourceRawArg d 1) v) (eval (sourceRawArg d 2) v))∧
      ¬atomTruth (eqN (eval (sourceRawArg d 1) v) (eval (sourceRawArg d 2) v)) (eval e v)):=by
  obtain ⟨x,t,u,p,fields,ht,hu,hp,hs,hs',fr⟩:=acceptedEqSubstRead _ _ h tag
  have pt:eval (sourceRawArg d 1) v=G t:=by rw [sourceRawArgRead,sourceArgM,fields,wordGet];rfl
  have pu:eval (sourceRawArg d 2) v=G u:=by rw [sourceRawArgRead,sourceArgM,fields,wordGet];rfl
  have pp:eval (sourceRawArg d 3) v=G p:=by rw [sourceRawArgRead,sourceArgM,fields,wordGet];rfl
  have hv:at1 termHeightPR (G t)≠Z:=((vTermIff _).mp ht).2
  have hv':at1 termHeightPR (G u)≠Z:=((vTermIff _).mp hu).2
  have cv:∀i:M,at2 varPR (G t) i=Z:=(termClosedExact _ hv).mp (pt ▸ hc)
  have cv':∀i:M,at2 varPR (G u) i=Z:=(termClosedExact _ hv').mp (pu ▸ hc')
  exact eqSubstDispatchValid _ _ _ _ _ _ _ (pp.symm ▸ ((vFormIff _).mp hp).2) (pt.symm ▸ hv) (pu.symm ▸ hv') (pt.symm ▸ cv) (pu.symm ▸ cv')

theorem acceptedEqSubstSeedRules (d f m k:M)(h:VProof d f)(tag:F (G d)=lit 9):
    ∃ x t u p:M,G (G d)=word [x,t,u,p]∧
      let s:=Preproof.at4 Preproof.seedPR d f m k
      let A:=eqN (G t) (G u)
      let B:=substN (G p) x (G t)
      let C:=substN (G p) x (G u)
      member (rawPos (impN A (impN B C))) (Preproof.endM s)∧
      member (rawPos (impN B C)) (disjExtend (impN A (impN B C)) (Preproof.endM s)):=by
  obtain ⟨x,t,u,p,fields,ht,hu,hp,hs,hs',fr⟩:=acceptedEqSubstRead d f h tag
  refine ⟨x,t,u,p,fields,?_,?_⟩
  · rw [(Preproof.seedFields d f m k).1,fr];exact memberHead _ _
  · rw [disjExtendImp];exact memberTail _ _ _ (memberHead _ _)
#print axioms allElimSourceProgramValid
#print axioms acceptedAllElimSeedRules
#print axioms eqSubstSourceProgramValid
#print axioms acceptedEqSubstSeedRules
end PALogic.Spec.PA.Signed.PairedIdentity
