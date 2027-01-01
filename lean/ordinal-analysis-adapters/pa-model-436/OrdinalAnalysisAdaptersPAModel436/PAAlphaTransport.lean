import OrdinalAnalysisAdaptersPAModel436.PAAlphaNormalizationProof

/-! Uniform PR transport between valid model formulas whose explicit
bottom-up alpha normal forms agree. Both directions and MP transport
use the actual original checker; there is no proof search. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M] {k : Nat}

def alphaOffset (p q : PR k) : PR k := inc (add (raw p) (raw q))
def alphaNormForm (o p : PR k) : PR k := canonF (two alphaRawPR (raw p) o)
def alphaNormForward (o p : PR k) : PR k := one first (two alphaProofPR (raw p) o)
def alphaNormBackward (o p : PR k) : PR k := one second (two alphaProofPR (raw p) o)

theorem alphaNormRead (o p : PR k) (v : Fin k→M) :
    eval (alphaNormForm o p) v=canonFN (at2 alphaRawPR (G (eval p v)) (eval o v)) := by
  rw [alphaNormForm,canonFE,twoE,rawModel]

theorem alphaNormValid (o p : PR k) (v : Fin k→M) (hp : VForm (eval p v)) :
    VForm (eval (alphaNormForm o p) v) := by
  rw [alphaNormRead,canonFValid]
  exact alphaValidRaw _ _ ((vFormIff _).mp hp).2

theorem alphaNormProofs (o p : PR k) (v : Fin k→M)
    (hp : VForm (eval p v)) (ho : G (eval p v)<ₚeval o v) :
    VProof (eval (alphaNormForward o p) v) (eval (mkImp p (alphaNormForm o p)) v) ∧
    VProof (eval (alphaNormBackward o p) v) (eval (mkImp (alphaNormForm o p) p) v) := by
  have h := alphaAccepted (eval o v) (G (eval p v)) ho ((vFormIff _).mp hp).2
  unfold AlphaAccepted at h
  unfold alphaNormForward alphaNormBackward
  simp only [oneE,fE,gE,twoE,rawModel,mkImp,canonFE,imp,binModel,alphaNormRead,sndPair]
  exact h

theorem alphaOffsets (p q : PR k) (v : Fin k→M) :
    G (eval p v)<ₚeval (alphaOffset p q) v ∧ G (eval q v)<ₚeval (alphaOffset p q) v := by
  rw [alphaOffset,incE,addE,rawModel,rawModel]
  exact ⟨leSucc (leParts _ _),leSucc (leParts' _ _)⟩

def alphaTransportProof (p q : PR k) : PR k :=
  let o := alphaOffset p q
  impChainProof p (alphaNormForm o p) q (alphaNormForward o p) (alphaNormBackward o q)

def alphaTransportMP (p q c : PR k) : PR k :=
  mpProof p q (alphaTransportProof p q) c

theorem alphaTransportValid (p q : PR k) (v : Fin k→M)
    (hp : VForm (eval p v)) (hq : VForm (eval q v))
    (h : eval (alphaNormForm (alphaOffset p q) p) v=eval (alphaNormForm (alphaOffset p q) q) v) :
    VProof (eval (alphaTransportProof p q) v) (eval (mkImp p q) v) := by
  let o := alphaOffset p q
  obtain ⟨lp,lq⟩ := alphaOffsets p q v
  obtain ⟨pF,_⟩ := alphaNormProofs o p v hp lp
  obtain ⟨_,qB⟩ := alphaNormProofs o q v hq lq
  have e : eval (mkImp (alphaNormForm o q) q) v=eval (mkImp (alphaNormForm o p) q) v := by
    simp only [mkImp,canonFE,imp,binModel,rawModel]
    rw [h]
  rw [e] at qB
  exact impChainValid _ _ _ _ _ v hp (alphaNormValid o p v hp) hq pF qB

theorem alphaTransportMPValid (p q c : PR k) (v : Fin k→M)
    (hc : VProof (eval c v) (eval p v)) (hq : VForm (eval q v))
    (h : eval (alphaNormForm (alphaOffset p q) p) v=eval (alphaNormForm (alphaOffset p q) q) v) :
    VProof (eval (alphaTransportMP p q c) v) (eval q v) :=
  mpProofValid _ _ _ _ v (alphaTransportValid p q v (proofRead hc).2.2 hq h) hc hq

#print axioms alphaNormProofs
#print axioms alphaTransportValid
#print axioms alphaTransportMPValid
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
