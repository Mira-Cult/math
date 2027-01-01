import OrdinalAnalysisAdaptersPAModel436.PAAlphaProof

set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M] {k : Nat}

def ctxMP (g p q c d : PR k) : PR k :=
  mpProof (mkImp g p) (mkImp g q)
    (mpProof (mkImp g (mkImp p q)) (mkImp (mkImp g p) (mkImp g q)) (k2Proof g p q) c) d

theorem ctxMPValid (g p q c d : PR k) (v : Fin k→M)
    (hg : VForm (eval g v)) (hp : VForm (eval p v)) (hq : VForm (eval q v))
    (hc : VProof (eval c v) (eval (mkImp g (mkImp p q)) v))
    (hd : VProof (eval d v) (eval (mkImp g p) v)) :
    VProof (eval (ctxMP g p q c d) v) (eval (mkImp g q) v) :=
  mpProofValid _ _ _ _ v
    (mpProofValid _ _ _ _ v (k2ProofValid _ _ _ v hg hp hq) hc
      (validImp _ _ v (validImp _ _ v hg hp) (validImp _ _ v hg hq))) hd
    (validImp _ _ v hg hq)

def exFalsoProof (p q : PR k) :=
  impChainProof (mkNeg p) (mkImp (mkNeg q) (mkNeg p)) (mkImp p q)
    (k1Proof (mkNeg p) (mkNeg q)) (k3Proof p q)

theorem exFalsoValid (p q : PR k) (v : Fin k→M) (hp : VForm (eval p v)) (hq : VForm (eval q v)) :
    VProof (eval (exFalsoProof p q) v) (eval (mkImp (mkNeg p) (mkImp p q)) v) :=
  impChainValid _ _ _ _ _ v (validNeg _ v hp)
    (validImp _ _ v (validNeg _ v hq) (validNeg _ v hp)) (validImp _ _ v hp hq)
    (k1ProofValid _ _ v (validNeg _ v hp) (validNeg _ v hq)) (k3ProofValid _ _ v hp hq)

def identityCode (p : PR k) :=
  let q := mkImp p p
  let a := mkImp p (mkImp q p)
  let c := mkImp p q
  let b := mkImp c q
  mpProof c q (mpProof a b (k2Proof p q p) (k1Proof p q)) (k1Proof p p)

theorem identityCodeValid (p : PR k) (v : Fin k→M) (hp : VForm (eval p v)) :
    VProof (eval (identityCode p) v) (eval (mkImp p p) v) := by
  have hq := validImp p p v hp hp
  exact mpProofValid _ _ _ _ v
    (mpProofValid _ _ _ _ v (k2ProofValid p _ p v hp hq hp)
      (k1ProofValid p _ v hp hq) (validImp _ _ v (validImp p _ v hp hq) hq))
    (k1ProofValid p p v hp hp) hq

def dneProof (p : PR k) :=
  let n := mkNeg p
  let nn := mkNeg n
  let nnn := mkNeg nn
  ctxMP nn nn p
    (impChainProof nn (mkImp n nnn) (mkImp nn p) (exFalsoProof n nnn) (k3Proof nn p))
    (identityCode nn)

theorem dneValid (p : PR k) (v : Fin k→M) (hp : VForm (eval p v)) :
    VProof (eval (dneProof p) v) (eval (mkImp (mkNeg (mkNeg p)) p) v) := by
  have hn := validNeg _ v hp
  have hnn := validNeg _ v hn
  have hnnn := validNeg _ v hnn
  exact ctxMPValid _ _ _ _ _ v hnn hnn hp
    (impChainValid _ _ _ _ _ v hnn (validImp _ _ v hn hnnn) (validImp _ _ v hnn hp)
      (exFalsoValid _ _ v hn hnnn) (k3ProofValid _ _ v hnn hp))
    (identityCodeValid _ v hnn)

def dniProof (p : PR k) :=
  mpProof (mkImp (mkNeg (mkNeg (mkNeg p))) (mkNeg p))
    (mkImp p (mkNeg (mkNeg p))) (k3Proof p (mkNeg (mkNeg p))) (dneProof (mkNeg p))

theorem dniValid (p : PR k) (v : Fin k→M) (hp : VForm (eval p v)) :
    VProof (eval (dniProof p) v) (eval (mkImp p (mkNeg (mkNeg p))) v) :=
  mpProofValid _ _ _ _ v (k3ProofValid _ _ v hp (validNeg _ v (validNeg _ v hp)))
    (dneValid _ v (validNeg _ v hp)) (validImp _ _ v hp (validNeg _ v (validNeg _ v hp)))

def negCongrProof (p q c : PR k) :=
  let nnP := mkNeg (mkNeg p)
  let nnQ := mkNeg (mkNeg q)
  mpProof (mkImp nnP nnQ) (mkImp (mkNeg q) (mkNeg p))
    (k3Proof (mkNeg q) (mkNeg p))
    (impChainProof nnP p nnQ (dneProof p) (impChainProof p q nnQ c (dniProof q)))

theorem negCongrValid (p q c : PR k) (v : Fin k→M)
    (hp : VForm (eval p v)) (hq : VForm (eval q v))
    (hc : VProof (eval c v) (eval (mkImp p q) v)) :
    VProof (eval (negCongrProof p q c) v) (eval (mkImp (mkNeg q) (mkNeg p)) v) :=
  mpProofValid _ _ _ _ v
    (k3ProofValid _ _ v (validNeg _ v hq) (validNeg _ v hp))
    (impChainValid _ _ _ _ _ v (validNeg _ v (validNeg _ v hp)) hp (validNeg _ v (validNeg _ v hq))
      (dneValid _ v hp) (impChainValid _ _ _ _ _ v hp hq (validNeg _ v (validNeg _ v hq)) hc (dniValid _ v hq)))
    (validImp _ _ v (validNeg _ v hq) (validNeg _ v hp))

def impCongrProof (p p' q q' a b : PR k) :=
  let g := mkImp p q
  let c := mkImp p' p
  let h := mkImp p' q
  let i := mkImp p' q'
  let u := impChainProof g (mkImp p' g) (mkImp c h) (k1Proof g p') (k2Proof p' p q)
  let w := mpProof c (mkImp g c) (k1Proof c g) a
  let left := ctxMP g c h u w
  let z := mkImp q q'
  let j := mkImp p' z
  let right := mpProof j (mkImp h i) (k2Proof p' q q')
    (mpProof z j (k1Proof z p') b)
  impChainProof g h i left right

theorem impCongrValid (p p' q q' a b : PR k) (v : Fin k→M)
    (hp : VForm (eval p v)) (hp' : VForm (eval p' v))
    (hq : VForm (eval q v)) (hq' : VForm (eval q' v))
    (ha : VProof (eval a v) (eval (mkImp p' p) v))
    (hb : VProof (eval b v) (eval (mkImp q q') v)) :
    VProof (eval (impCongrProof p p' q q' a b) v)
      (eval (mkImp (mkImp p q) (mkImp p' q')) v) := by
  have hg := validImp p q v hp hq
  have hc := validImp p' p v hp' hp
  have hh := validImp p' q v hp' hq
  have hi := validImp p' q' v hp' hq'
  have hz := validImp q q' v hq hq'
  have hj := validImp p' _ v hp' hz
  unfold impCongrProof
  exact impChainValid _ _ _ _ _ v hg hh hi
    (ctxMPValid _ _ _ _ _ v hg hc hh
      (impChainValid _ _ _ _ _ v hg (validImp _ _ v hp' hg) (validImp _ _ v hc hh)
        (k1ProofValid _ _ v hg hp') (k2ProofValid _ _ _ v hp' hp hq))
      (mpProofValid _ _ _ _ v (k1ProofValid _ _ v hc hg) ha (validImp _ _ v hg hc)))
    (mpProofValid _ _ _ _ v (k2ProofValid _ _ _ v hp' hq hq')
      (mpProofValid _ _ _ _ v (k1ProofValid _ _ v hz hp') hb hj) (validImp _ _ v hh hi))

#print axioms negCongrValid
#print axioms impCongrValid
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
