import OrdinalAnalysisAdaptersPAModel436.PALogicalAlphaNormalizationProof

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

def logicalAlphaOffset (p q : PR k) : PR k := inc (add (raw p) (raw q))
def logicalAlphaNormForm (o p : PR k) : PR k := canonF (two logicalAlphaRawPR (raw p) o)
def logicalAlphaNormForward (o p : PR k) : PR k := one first (two logicalAlphaProofPR (raw p) o)
def logicalAlphaNormBackward (o p : PR k) : PR k := one second (two logicalAlphaProofPR (raw p) o)

theorem logicalAlphaNormRead (o p : PR k) (v : Fin k→M) :
    eval (logicalAlphaNormForm o p) v=canonFN (at2 logicalAlphaRawPR (G (eval p v)) (eval o v)) := by
  rw [logicalAlphaNormForm,canonFE,twoE,rawModel]

theorem logicalAlphaNormValid (o p : PR k) (v : Fin k→M) (hp : VForm (eval p v)) :
    VForm (eval (logicalAlphaNormForm o p) v) := by
  rw [logicalAlphaNormRead,canonFValid]
  exact logicalAlphaValidRaw _ _ ((vFormIff _).mp hp).2

theorem logicalAlphaNormProofs (o p : PR k) (v : Fin k→M)
    (hp : VForm (eval p v)) (ho : G (eval p v)<ₚeval o v) :
    VProof (eval (logicalAlphaNormForward o p) v) (eval (mkImp p (logicalAlphaNormForm o p)) v) ∧
    VProof (eval (logicalAlphaNormBackward o p) v) (eval (mkImp (logicalAlphaNormForm o p) p) v) := by
  have h := logicalAlphaAccepted (eval o v) (G (eval p v)) ho ((vFormIff _).mp hp).2
  unfold LogicalAlphaAccepted at h
  unfold logicalAlphaNormForward logicalAlphaNormBackward
  simp only [oneE,fE,gE,twoE,rawModel,mkImp,canonFE,imp,binModel,logicalAlphaNormRead,sndPair]
  exact h

theorem logicalAlphaOffsets (p q : PR k) (v : Fin k→M) :
    G (eval p v)<ₚeval (logicalAlphaOffset p q) v ∧ G (eval q v)<ₚeval (logicalAlphaOffset p q) v := by
  rw [logicalAlphaOffset,incE,addE,rawModel,rawModel]
  exact ⟨leSucc (leParts _ _),leSucc (leParts' _ _)⟩

def logicalAlphaTransportProof (p q : PR k) : PR k :=
  let o := logicalAlphaOffset p q
  impChainProof p (logicalAlphaNormForm o p) q (logicalAlphaNormForward o p) (logicalAlphaNormBackward o q)

def logicalAlphaTransportMP (p q c : PR k) : PR k :=
  mpProof p q (logicalAlphaTransportProof p q) c

theorem logicalAlphaTransportValid (p q : PR k) (v : Fin k→M)
    (hp : VForm (eval p v)) (hq : VForm (eval q v))
    (h : eval (logicalAlphaNormForm (logicalAlphaOffset p q) p) v=eval (logicalAlphaNormForm (logicalAlphaOffset p q) q) v) :
    VProof (eval (logicalAlphaTransportProof p q) v) (eval (mkImp p q) v) := by
  let o := logicalAlphaOffset p q
  obtain ⟨lp,lq⟩ := logicalAlphaOffsets p q v
  obtain ⟨pF,_⟩ := logicalAlphaNormProofs o p v hp lp
  obtain ⟨_,qB⟩ := logicalAlphaNormProofs o q v hq lq
  have e : eval (mkImp (logicalAlphaNormForm o q) q) v=eval (mkImp (logicalAlphaNormForm o p) q) v := by
    simp only [mkImp,canonFE,imp,binModel,rawModel]
    rw [h]
  rw [e] at qB
  exact impChainValid _ _ _ _ _ v hp (logicalAlphaNormValid o p v hp) hq pF qB

theorem logicalAlphaTransportMPValid (p q c : PR k) (v : Fin k→M)
    (hc : VProof (eval c v) (eval p v)) (hq : VForm (eval q v))
    (h : eval (logicalAlphaNormForm (logicalAlphaOffset p q) p) v=eval (logicalAlphaNormForm (logicalAlphaOffset p q) q) v) :
    VProof (eval (logicalAlphaTransportMP p q c) v) (eval q v) :=
  mpProofValid _ _ _ _ v (logicalAlphaTransportValid p q v (proofRead hc).2.2 hq h) hc hq

def logicalAlphaTransportAt (o p q : PR k) : PR k :=
  impChainProof p (logicalAlphaNormForm o p) q (logicalAlphaNormForward o p) (logicalAlphaNormBackward o q)

def logicalAlphaTransportMPAt (o p q c : PR k) : PR k :=
  mpProof p q (logicalAlphaTransportAt o p q) c

theorem logicalAlphaTransportAtValid (o p q : PR k) (v : Fin k→M)
    (hp : VForm (eval p v)) (hq : VForm (eval q v))
    (lp : G (eval p v)<ₚeval o v) (lq : G (eval q v)<ₚeval o v)
    (h : eval (logicalAlphaNormForm o p) v=eval (logicalAlphaNormForm o q) v) :
    VProof (eval (logicalAlphaTransportAt o p q) v) (eval (mkImp p q) v) := by
  obtain ⟨pF,_⟩ := logicalAlphaNormProofs o p v hp lp
  obtain ⟨_,qB⟩ := logicalAlphaNormProofs o q v hq lq
  have e : eval (mkImp (logicalAlphaNormForm o q) q) v=eval (mkImp (logicalAlphaNormForm o p) q) v := by
    simp only [mkImp,canonFE,imp,binModel,rawModel]
    rw [h]
  rw [e] at qB
  exact impChainValid _ _ _ _ _ v hp (logicalAlphaNormValid o p v hp) hq pF qB

theorem logicalAlphaTransportMPAtValid (o p q c : PR k) (v : Fin k→M)
    (hc : VProof (eval c v) (eval p v)) (hq : VForm (eval q v))
    (lp : G (eval p v)<ₚeval o v) (lq : G (eval q v)<ₚeval o v)
    (h : eval (logicalAlphaNormForm o p) v=eval (logicalAlphaNormForm o q) v) :
    VProof (eval (logicalAlphaTransportMPAt o p q c) v) (eval q v) :=
  mpProofValid _ _ _ _ v (logicalAlphaTransportAtValid o p q v (proofRead hc).2.2 hq lp lq h) hc hq

#print axioms logicalAlphaTransportMPAtValid
#print axioms logicalAlphaNormProofs
#print axioms logicalAlphaTransportValid
#print axioms logicalAlphaTransportMPValid
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
