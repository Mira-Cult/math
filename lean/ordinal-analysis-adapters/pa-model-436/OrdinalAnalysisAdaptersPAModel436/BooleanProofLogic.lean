import OrdinalAnalysisAdaptersPAModel436.QuantifiedProofLogic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
open CodeDeriv CodeHyp

theorem andCodeValid (p q:PR k)(v:Fin k→M)(hp:VForm (eval p v))(hq:VForm (eval q v)) :
    VForm (eval (mkAnd p q) v) := validNeg _ v (validImp _ _ v hp (validNeg _ v hq))
theorem orCodeValid (p q:PR k)(v:Fin k→M)(hp:VForm (eval p v))(hq:VForm (eval q v)) :
    VForm (eval (mkOr p q) v) := validImp _ _ v (validNeg _ v hp) hq

def andLeftProof (p q:PR k):PR k :=
  let a:=mkImp p (mkNeg q)
  impChainProof (mkNeg a) (mkNeg (mkNeg p)) p
    (negCongrProof (mkNeg p) a (exFalsoProof p (mkNeg q))) (dneProof p)
theorem andLeftValid (p q:PR k)(v:Fin k→M)(hp:VForm (eval p v))(hq:VForm (eval q v)) :
    VProof (eval (andLeftProof p q) v) (eval (mkImp (mkAnd p q) p) v) := by
  have hn:=validNeg q v hq
  have ha:=validImp p (mkNeg q) v hp hn
  exact impChainValid _ _ _ _ _ v (validNeg _ v ha) (validNeg _ v (validNeg _ v hp)) hp
    (negCongrValid _ _ _ v (validNeg _ v hp) ha (exFalsoValid p _ v hp hn)) (dneValid _ v hp)

def andRightProof (p q:PR k):PR k :=
  let a:=mkImp p (mkNeg q)
  impChainProof (mkNeg a) (mkNeg (mkNeg q)) q
    (negCongrProof (mkNeg q) a (k1Proof (mkNeg q) p)) (dneProof q)
theorem andRightValid (p q:PR k)(v:Fin k→M)(hp:VForm (eval p v))(hq:VForm (eval q v)) :
    VProof (eval (andRightProof p q) v) (eval (mkImp (mkAnd p q) q) v) := by
  have hn:=validNeg q v hq
  have ha:=validImp p (mkNeg q) v hp hn
  exact impChainValid _ _ _ _ _ v (validNeg _ v ha) (validNeg _ v hn) hq
    (negCongrValid _ _ _ v hn ha (k1ProofValid _ _ v hn hp)) (dneValid _ v hq)

def andIntroTree (p q:PR k):CodeDeriv [] (mkImp p (mkImp q (mkAnd p q))) :=
  let a:=mkImp p (mkNeg q)
  let n:=mkNeg (mkNeg a)
  let d:CodeDeriv [n,p] (mkNeg q):=
    .mp (.mp (.raw _ (dneProof a)) (.hyp (.here [p]))) (.hyp (.there (.here [])))
  let e:CodeDeriv [p] (mkImp q (mkNeg a)):=
    .mp (.raw _ (k3Proof q (mkNeg a))) d.deduce
  e.deduce

def andIntroProof (p q:PR k):PR k := (andIntroTree p q).close
theorem andIntroValid (p q:PR k)(v:Fin k→M)(hp:VForm (eval p v))(hq:VForm (eval q v)) :
    VProof (eval (andIntroProof p q) v) (eval (mkImp p (mkImp q (mkAnd p q))) v) := by
  let a:=mkImp p (mkNeg q)
  let n:=mkNeg (mkNeg a)
  let d:CodeDeriv [n,p] (mkNeg q):=
    .mp (.mp (.raw _ (dneProof a)) (.hyp (.here [p]))) (.hyp (.there (.here [])))
  let e:CodeDeriv [p] (mkImp q (mkNeg a)):=
    .mp (.raw _ (k3Proof q (mkNeg a))) d.deduce
  have hnq:=validNeg q v hq
  have ha:=validImp _ _ v hp hnq
  have hna:=validNeg _ v ha
  have hn:=validNeg _ v hna
  have hd:d.Good v:=⟨⟨⟨validImp _ _ v hn ha,dneValid a v ha⟩,hn,ha⟩,hp,hnq⟩
  -- k3 is (¬B→¬A)→(A→B), with A=q and B=¬a.
  have he:e.Good v:=⟨⟨validImp _ _ v (validImp _ _ v hn hnq) (validImp _ _ v hq hna),k3ProofValid _ _ v hq hna⟩,d.deduceGood v hn hd,validImp _ _ v hq hna⟩
  exact e.deduce.closeValid v (e.deduceGood v hp he)

def orLeftProof (p q:PR k):PR k := exchangeProof (mkNeg p) p q (exFalsoProof p q)
theorem orLeftValid (p q:PR k)(v:Fin k→M)(hp:VForm (eval p v))(hq:VForm (eval q v)) :
    VProof (eval (orLeftProof p q) v) (eval (mkImp p (mkOr p q)) v) :=
  exchangeValid _ _ _ _ v (validNeg _ v hp) hp hq (exFalsoValid _ _ v hp hq)

def orRightProof (p q:PR k):PR k := k1Proof q (mkNeg p)
theorem orRightValid (p q:PR k)(v:Fin k→M)(hp:VForm (eval p v))(hq:VForm (eval q v)) :
    VProof (eval (orRightProof p q) v) (eval (mkImp q (mkOr p q)) v) := k1ProofValid _ _ v hq (validNeg _ v hp)

def orElimTree (p q r a b:PR k):CodeDeriv [] (mkImp (mkOr p q) r) :=
  let o:=mkOr p q
  let n:=mkNeg r
  let d:CodeDeriv [n,o] r:=
    .mp (.raw _ b) (.mp (.hyp (.there (.here [])))
      (.mp (.raw _ (negCongrProof p r a)) (.hyp (.here [o]))))
  -- Deduction first retires the temporary negative premise. The use of
  -- classical absurdity is compiled by the open-context derivation.
  let t:=mkImp r r
  let e:CodeDeriv [n,o] (mkNeg t):=
    .mp (.mp (.raw _ (exFalsoProof r (mkNeg t))) (.hyp (.here [o]))) d
  let f:CodeDeriv [o] (mkImp t r):=.mp (.raw _ (k3Proof t r)) e.deduce
  let g:CodeDeriv [o] r:=.mp f (.raw _ (identityCode r))
  g.deduce

def orElimProof (p q r a b:PR k):PR k := (orElimTree p q r a b).close
theorem orElimValid (p q r a b:PR k)(v:Fin k→M)
    (hp:VForm (eval p v))(hq:VForm (eval q v))(hr:VForm (eval r v))
    (ha:VProof (eval a v) (eval (mkImp p r) v))
    (hb:VProof (eval b v) (eval (mkImp q r) v)) :
    VProof (eval (orElimProof p q r a b) v) (eval (mkImp (mkOr p q) r) v) := by
  let o:=mkOr p q
  let n:=mkNeg r
  let d:CodeDeriv [n,o] r:=
    .mp (.raw _ b) (.mp (.hyp (.there (.here [])))
      (.mp (.raw _ (negCongrProof p r a)) (.hyp (.here [o]))))
  let t:=mkImp r r
  let e:CodeDeriv [n,o] (mkNeg t):=
    .mp (.mp (.raw _ (exFalsoProof r (mkNeg t))) (.hyp (.here [o]))) d
  let f:CodeDeriv [o] (mkImp t r):=.mp (.raw _ (k3Proof t r)) e.deduce
  let g:CodeDeriv [o] r:=.mp f (.raw _ (identityCode r))
  have hn:=validNeg r v hr
  have hnp:=validNeg p v hp
  have ho:=orCodeValid p q v hp hq
  have ht:=validImp _ _ v hr hr
  have hnt:=validNeg _ v ht
  have hd:d.Good v:=⟨⟨validImp _ _ v hq hr,hb⟩,⟨ho,
    ⟨⟨validImp _ _ v hn hnp,negCongrValid p r a v hp hr ha⟩,hn,hnp⟩,hq⟩,hr⟩
  have he:e.Good v:=⟨⟨⟨validImp _ _ v hn (validImp _ _ v hr hnt),exFalsoValid _ _ v hr hnt⟩,hn,validImp _ _ v hr hnt⟩,hd,hnt⟩
  have hf:f.Good v:=⟨⟨validImp _ _ v (validImp _ _ v hn hnt) (validImp _ _ v ht hr),k3ProofValid _ _ v ht hr⟩,e.deduceGood v hn he,validImp _ _ v ht hr⟩
  have hg:g.Good v:=⟨hf,⟨ht,identityCodeValid _ v hr⟩,hr⟩
  exact g.deduce.closeValid v (g.deduceGood v ho hg)

#print axioms andIntroValid
#print axioms orElimValid
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
