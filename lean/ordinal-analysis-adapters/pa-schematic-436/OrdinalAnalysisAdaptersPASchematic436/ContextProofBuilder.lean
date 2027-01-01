import OrdinalAnalysisAdaptersPAModel436.AgreementRosterProof
import OrdinalAnalysisAdaptersPASchematic436.GraphLawCongruence
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax.Model
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
/-- Right-associated finite conjunction of actual proof certificates
under a single context, using the shared exact conjunction shape. -/
def ctxConjProof (g:PR k):List (PR k×PR k)→PR k
  | []=>weakenCode g (mkEq mkZero mkZero) (eqReflProof mkZero)
  | [(_p,c)]=>c
  | (p,c)::(q,b)::rest=>
    ctxAndProof g p (graphConjCode (((q,b)::rest).map Prod.fst)) c (ctxConjProof g ((q,b)::rest))

theorem ctxConjValid (g:PR k)(fs:List (PR k×PR k))(v:Fin k→M)(hg:VForm (eval g v))
    (h:∀ a∈fs,VForm (eval a.1 v) ∧ VProof (eval a.2 v) (eval (mkImp g a.1) v)):
    VProof (eval (ctxConjProof g fs) v) (eval (mkImp g (graphConjCode (fs.map Prod.fst))) v):=by
  induction fs with
  | nil=>exact weakenValid _ _ _ v hg (validEq _ _ _ (validZero _) (validZero _)) (eqReflProofValid _ _ (validZero _))
  | cons a rest ih=>
    rcases a with ⟨p,c⟩
    cases rest with
    | nil=>exact (h (p,c) (by simp)).2
    | cons q rest=>
      have hp:=h (p,c) (by simp)
      have hq:=graphConjCodeValid ((q::rest).map Prod.fst) v (by
        intro r hr
        obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hr
        exact (h a (by simp [ha])).1)
      exact ctxAndValid _ _ _ _ _ v hg hp.1 hq hp.2 (ih (fun a ha=>h a (by simp [ha])))

def curryTree (g p q c:PR k):CodeDeriv [p,g] q:=
  let hp:CodeDeriv [p,g] p:=.hyp (.here [g])
  let hg:CodeDeriv [p,g] g:=.hyp (.there (.here []))
  let and:CodeDeriv [p,g] (mkAnd g p):=.mp (.mp (.raw _ (andIntroProof g p)) hg) hp
  .mp (.raw _ c) and
def curryProof (g p q c:PR k):PR k:=(curryTree g p q c).deduce.deduce.close
theorem curryValid (g p q c:PR k)(v:Fin k→M)
    (hg:VForm (eval g v))(hp:VForm (eval p v))(hq:VForm (eval q v))
    (hc:VProof (eval c v) (eval (mkImp (mkAnd g p) q) v)):
    VProof (eval (curryProof g p q c) v) (eval (mkImp g (mkImp p q)) v):=by
  have ha:=andCodeValid g p v hg hp
  have hr:=validImp p (mkAnd g p) v hp ha
  have hd:(curryTree g p q c).Good v:=by
    exact ⟨⟨validImp _ _ v ha hq,hc⟩,⟨⟨⟨validImp _ _ v hg hr,andIntroValid g p v hg hp⟩,hg,hr⟩,hp,ha⟩,hq⟩
  exact (curryTree g p q c).deduce.deduce.closeValid v ((curryTree g p q c).deduce.deduceGood v hg ((curryTree g p q c).deduceGood v hp hd))

#print axioms ctxConjValid
#print axioms curryValid
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
