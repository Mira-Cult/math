import OrdinalAnalysisAdaptersPAModel436.BooleanProofLogic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

/-- Build the implication to a conjunction from two actual context
implication certificates, with the same exact context formula. -/
def weakenCode (g p c:PR k):PR k := mpProof p (mkImp g p) (k1Proof p g) c
theorem weakenValid (g p c:PR k)(v:Fin k→M)
    (hg:VForm (eval g v))(hp:VForm (eval p v))(hc:VProof (eval c v) (eval p v)):
    VProof (eval (weakenCode g p c) v) (eval (mkImp g p) v) :=
  mpProofValid _ _ _ _ v (k1ProofValid p g v hp hg) hc (validImp _ _ v hg hp)

def ctxAndProof (g p q a b:PR k):PR k :=
  ctxMP g q (mkAnd p q)
    (ctxMP g p (mkImp q (mkAnd p q)) (weakenCode g (mkImp p (mkImp q (mkAnd p q))) (andIntroProof p q)) a) b
theorem ctxAndValid (g p q a b:PR k)(v:Fin k→M)
    (hg:VForm (eval g v))(hp:VForm (eval p v))(hq:VForm (eval q v))
    (ha:VProof (eval a v) (eval (mkImp g p) v))(hb:VProof (eval b v) (eval (mkImp g q) v)):
    VProof (eval (ctxAndProof g p q a b) v) (eval (mkImp g (mkAnd p q)) v) := by
  have hAnd:=andCodeValid p q v hp hq
  have hqA:=validImp q _ v hq hAnd
  exact ctxMPValid _ _ _ _ _ v hg hq hAnd
    (ctxMPValid _ _ _ _ _ v hg hp hqA
      (weakenValid _ _ _ v hg (validImp _ _ v hp hqA) (andIntroValid p q v hp hq)) ha) hb

/-- The agreement proof fold's parameter is a pair of the actual context
formula code and a packed numerical roster of (formula, proof) pairs.
Each proof must establish its row under the same context. The fold is
an actual PR program even when the model row count is nonstandard. -/
def rosterBase : PR 1 :=
  let g:=one first (.proj 0)
  let p:=mkEq mkZero mkZero
  Aperture.Code.pair p (weakenCode g p (eqReflProof mkZero))

def rosterStep : PR 3 :=
  let prev:PR 3:=.proj 0
  let i:PR 3:=.proj 1
  let prm:PR 3:=.proj 2
  let g:=one first prm
  let rows:=one second prm
  let item:=two wordGetDPR i rows
  let p:=one first prev
  let a:=one second prev
  let q:=one first item
  let b:=one second item
  Aperture.Code.pair (mkAnd p q) (ctxAndProof g p q a b)

def rosterCompile : PR 2 := .recN rosterBase rosterStep

/-- In-model code predicate for each independently supplied row. -/
def rosterRowOk (g rows i:M):Prop :=
  let row:=at2 wordGetDPR i rows
  VForm (F row) ∧ VProof (G row) (at2 (mkImp (.proj 0) (.proj 1)) g (F row))

def rosterOutOk (g out:M):Prop :=
  VForm (F out) ∧ VProof (G out) (at2 (mkImp (.proj 0) (.proj 1)) g (F out))

theorem rosterBaseValid (g rows:M)(hg:VForm g) :
    rosterOutOk g (at1 rosterBase (pairN g rows)) := by
  let v:=push (pairN g rows) Fin.elim0
  let p:PR 1:=mkEq mkZero mkZero
  let a:PR 1:=one first (.proj 0)
  have hpa:VForm (eval p v):=validEq _ _ v (validZero v) (validZero v)
  have hga:eval a v=g:=by unfold a;rw [oneE,Equations.proj,fE];exact fstPair _ _
  have hg':VForm (eval a v):=hga.symm ▸ hg
  have hc:=weakenValid a p (eqReflProof mkZero) v hg' hpa (eqReflProofValid _ v (validZero v))
  unfold rosterOutOk rosterBase at1
  rw [pairE,fstPair,sndPair]
  refine ⟨hpa,?_⟩
  change VProof (eval (weakenCode a p (eqReflProof mkZero)) v) _
  simp only [at2,mkImp,canonFE,imp,binModel,rawModel,Equations.proj,hga] at hc ⊢
  exact hc

theorem rosterStepValid (g rows prev i:M)(hg:VForm g)
    (hprev:rosterOutOk g prev)(hrow:rosterRowOk g rows i) :
    rosterOutOk g (at3 rosterStep prev i (pairN g rows)) := by
  let v:=push prev (push i (push (pairN g rows) Fin.elim0))
  let gP:PR 3:=one first (.proj 2)
  let rowsP:PR 3:=one second (.proj 2)
  let item:=two wordGetDPR (.proj (1:Fin 3)) rowsP
  let p:=one first (.proj (0:Fin 3))
  let a:=one second (.proj (0:Fin 3))
  let q:=one first item
  let b:=one second item
  have eg:eval gP v=g:=by unfold gP;rw [oneE,Equations.proj,fE];exact fstPair _ _
  have er:eval rowsP v=rows:=by unfold rowsP;rw [oneE,Equations.proj,gE];exact sndPair _ _
  have ei:eval item v=at2 wordGetDPR i rows:=by unfold item;rw [twoE,Equations.proj,er];rfl
  have ep:eval p v=F prev:=by unfold p;rw [oneE,Equations.proj,fE];rfl
  have ea:eval a v=G prev:=by unfold a;rw [oneE,Equations.proj,gE];rfl
  have eq:eval q v=F (at2 wordGetDPR i rows):=by unfold q;rw [oneE,ei,fE]
  have eb:eval b v=G (at2 wordGetDPR i rows):=by unfold b;rw [oneE,ei,gE]
  obtain ⟨hp,ha⟩:=hprev
  obtain ⟨hq,hb⟩:=hrow
  have ha':VProof (eval a v) (eval (mkImp gP p) v):=by
    rw [ea];simp only [mkImp,canonFE,imp,binModel,rawModel,eg,ep]
    simp only [at2,mkImp,canonFE,imp,binModel,rawModel,Equations.proj] at ha
    exact ha
  have hb':VProof (eval b v) (eval (mkImp gP q) v):=by
    rw [eb];simp only [mkImp,canonFE,imp,binModel,rawModel,eg,eq]
    simp only [at2,mkImp,canonFE,imp,binModel,rawModel,Equations.proj] at hb
    exact hb
  have hh:=ctxAndValid gP p q a b v (eg.symm ▸ hg) (ep.symm ▸ hp) (eq.symm ▸ hq) ha' hb'
  unfold rosterOutOk at3 rosterStep
  rw [pairE,fstPair,sndPair]
  refine ⟨andCodeValid p q v (ep.symm ▸ hp) (eq.symm ▸ hq),?_⟩
  change VProof (eval (ctxAndProof gP p q a b) v) _
  simp only [at2,mkImp,canonFE,imp,binModel,rawModel,Equations.proj,eg] at hh ⊢
  exact hh

theorem rosterCompileValid (g rows n:M)(hg:VForm g)
    (hrows:∀ i:M,i<ₚ n→rosterRowOk g rows i) :
    rosterOutOk g (at2 rosterCompile n (pairN g rows)) := by
  have all : ∀ m:M,m≤ₚ n→rosterOutOk g (at2 rosterCompile m (pairN g rows)) := by
    apply Aperture.PRA.Model.induction (fun m=>m≤ₚ n→rosterOutOk g (at2 rosterCompile m (pairN g rows)))
      (by unfold rosterOutOk PALogic.Spec.PA.Certificate.NumericalCheck.Model.VProof PALogic.Spec.PA.NumericSyntax.Model.VForm LEq;pra_matrix)
    · intro _
      unfold at2 rosterCompile
      rw [Equations.recZ]
      exact rosterBaseValid _ _ hg
    · intro m ih h
      have p:=ih (leTrans (leStep m) h)
      have r:=hrows m h
      unfold at2 rosterCompile
      rw [Equations.recS]
      exact rosterStepValid _ _ _ _ hg p r
  exact all n (leR n)

abbrev rosterFormula (g rows n:M):M := F (at2 rosterCompile n (pairN g rows))

/-- The generated conjunction is valid independent of the proof fields;
this is needed before extracting any of its assumption rows. -/
theorem rosterFormulaValid (g rows n:M)
    (hrows:∀ i:M,i<ₚ n→VForm (F (at2 wordGetDPR i rows))) : VForm (rosterFormula g rows n) := by
  have all : ∀ m:M,m≤ₚ n→VForm (rosterFormula g rows m) := by
    apply Aperture.PRA.Model.induction (fun m=>m≤ₚ n→VForm (rosterFormula g rows m))
      (by unfold rosterFormula VForm LEq;pra_matrix)
    · intro _
      unfold rosterFormula at2 rosterCompile rosterBase
      rw [Equations.recZ,pairE,fstPair]
      exact validEq _ _ _ (validZero _) (validZero _)
    · intro m ih h
      have hp:=ih (leTrans (leStep m) h)
      have hq:=hrows m h
      unfold rosterFormula at2 rosterCompile
      rw [Equations.recS]
      change VForm (F (eval rosterStep (push (at2 rosterCompile m (pairN g rows)) (push m (push (pairN g rows) Fin.elim0)))))
      unfold rosterStep
      rw [pairE,fstPair]
      apply andCodeValid
      · rw [oneE,Equations.proj,fE];exact hp
      · rw [oneE,twoE,Equations.proj,oneE,Equations.proj,gE]
        change VForm (at1 first (at2 wordGetDPR m (G (pairN g rows))))
        rw [sndPair,fE];exact hq
  exact all n (leR n)

/-- Project one actual row of the nested conjunction by a numerical PR
fold of the original left/right conjunction elimination proof codes.
The code of the original prefix, and not just its truth value, is used. -/
def rosterProjectStep : PR 3 :=
  let prev:PR 3:=.proj 0
  let n:PR 3:=.proj 1
  let prm:PR 3:=.proj 2
  let i:=one second prm
  let p:=one first (two rosterCompile n (one first prm))
  let rows:=one second (one first prm)
  let q:=one first (two wordGetDPR n rows)
  let r:=one first (two wordGetDPR i rows)
  eqIf n i (andRightProof p q)
    (impChainProof (mkAnd p q) p r (andLeftProof p q) prev)

def rosterProject : PR 2 := .recN .zero rosterProjectStep

theorem rosterFormulaSucc (g rows n:M) :
    rosterFormula g rows (S n)=at2 (mkAnd (.proj 0) (.proj 1)) (rosterFormula g rows n) (F (at2 wordGetDPR n rows)) := by
  let v:=push (at2 rosterCompile n (pairN g rows)) (push n (push (pairN g rows) Fin.elim0))
  let p:=one first (.proj (0:Fin 3))
  let q:=one first (two wordGetDPR (.proj (1:Fin 3)) (one second (.proj 2)))
  have ep:eval p v=rosterFormula g rows n:=by unfold p;rw [oneE,Equations.proj,fE];rfl
  have eq:eval q v=F (at2 wordGetDPR n rows):=by
    unfold q
    rw [oneE,twoE,Equations.proj,oneE,Equations.proj,gE,fE]
    change F (at2 wordGetDPR n (G (pairN g rows)))=_
    rw [sndPair]
  change F (eval rosterCompile (push (S n) (push (pairN g rows) Fin.elim0)))=_
  unfold rosterCompile
  rw [Equations.recS]
  change F (eval rosterStep v)=_
  unfold rosterStep
  rw [pairE,fstPair]
  change eval (mkAnd p q) v=_
  simp only [at2,mkAnd,mkNeg,mkImp,canonFE,PALogic.Spec.PA.Certificate.NumericalCheck.neg,taggedModel,imp,binModel,rawModel,sndPair,Equations.proj,ep,eq]
  rfl

theorem rosterProjectValid (g rows n i:M)(hi:i<ₚ n)
    (hrows:∀ j:M,j<ₚ n→VForm (F (at2 wordGetDPR j rows))) :
    VProof (at2 rosterProject n (pairN (pairN g rows) i))
      (at2 (mkImp (.proj 0) (.proj 1)) (rosterFormula g rows n) (F (at2 wordGetDPR i rows))) := by
  have hr:=hrows i hi
  have all : ∀ m:M,m≤ₚ n→i<ₚ m→VProof (at2 rosterProject m (pairN (pairN g rows) i))
      (at2 (mkImp (.proj 0) (.proj 1)) (rosterFormula g rows m) (F (at2 wordGetDPR i rows))) := by
    apply Aperture.PRA.Model.induction
      (fun m=>m≤ₚ n→i<ₚ m→VProof (at2 rosterProject m (pairN (pairN g rows) i))
      (at2 (mkImp (.proj 0) (.proj 1)) (rosterFormula g rows m) (F (at2 wordGetDPR i rows))))
      (by unfold rosterFormula VProof LTh LEq;pra_matrix)
    · intro _ h;exact False.elim (noSuccZ _ h)
    · intro m ih hn him
      have hp:=rosterFormulaValid g rows m (fun j hj=>hrows j (leTrans hj (leTrans (leStep m) hn)))
      have hq:=hrows m hn
      let prev:=at2 rosterProject m (pairN (pairN g rows) i)
      let v:=push prev (push m (push (pairN (pairN g rows) i) Fin.elim0))
      let p:=one first (two rosterCompile (.proj (1:Fin 3)) (one first (.proj 2)))
      let rowsP:=one second (one first (.proj (2:Fin 3)))
      let q:=one first (two wordGetDPR (.proj (1:Fin 3)) rowsP)
      let ix:=one second (.proj (2:Fin 3))
      let r:=one first (two wordGetDPR ix rowsP)
      have ex:eval ix v=i:=by unfold ix;rw [oneE,Equations.proj,gE];exact sndPair _ _
      have erows:eval rowsP v=rows:=by unfold rowsP;rw [oneE,oneE,Equations.proj,fE,gE];change G (F (pairN (pairN g rows) i))=_;rw [fstPair,sndPair]
      have ep:eval p v=rosterFormula g rows m:=by unfold p;rw [oneE,twoE,Equations.proj,oneE,Equations.proj,fE];change F (at2 rosterCompile m (F (pairN (pairN g rows) i)))=_;rw [fstPair]
      have eq:eval q v=F (at2 wordGetDPR m rows):=by unfold q;rw [oneE,twoE,Equations.proj,erows,fE];rfl
      have er:eval r v=F (at2 wordGetDPR i rows):=by unfold r;rw [oneE,twoE,ex,erows,fE]
      have hpp:VForm (eval p v):=ep.symm ▸ hp
      have hqq:VForm (eval q v):=eq.symm ▸ hq
      have hrr:VForm (eval r v):=er.symm ▸ hr
      have hform:eval (mkAnd p q) v=rosterFormula g rows (S m):=by
        rw [rosterFormulaSucc]
        simp only [at2,mkAnd,mkNeg,mkImp,canonFE,PALogic.Spec.PA.Certificate.NumericalCheck.neg,taggedModel,imp,binModel,rawModel,sndPair,Equations.proj,ep,eq]
        rfl
      unfold at2 rosterProject
      rw [Equations.recS]
      change VProof (eval rosterProjectStep v) _
      unfold rosterProjectStep
      rw [eqIfE',Equations.proj,ex]
      change VProof (if m=i then eval (andRightProof p q) v else eval (impChainProof (mkAnd p q) p r (andLeftProof p q) (.proj 0)) v) _
      by_cases e:m=i
      · rw [ite_eq_left e]
        change VProof (eval (andRightProof p q) v) _
        have hh:=andRightValid p q v hpp hqq
        have eqi:eval q v=F (at2 wordGetDPR i rows):=eq.trans (congrArg (fun j=>F (at2 wordGetDPR j rows)) e)
        simp only [mkImp,canonFE,imp,binModel,rawModel,hform,eqi] at hh
        simp only [at2,mkImp,canonFE,imp,binModel,rawModel,Equations.proj]
        exact hh
      · rw [ite_eq_right e]
        change VProof (eval (impChainProof (mkAnd p q) p r (andLeftProof p q) (.proj 0)) v) _
        have him':i<ₚ m:=by
          rcases ltOrEq (lePred him) with hh|hh
          · exact hh
          · exact False.elim (e hh.symm)
        have hprev:=ih (leTrans (leStep m) hn) him'
        have hpre:VProof (eval (.proj (0:Fin 3)) v) (eval (mkImp p r) v):=by
          simp only [Equations.proj]
          change VProof prev _
          simp only [mkImp,canonFE,imp,binModel,rawModel,ep,er]
          simp only [at2,mkImp,canonFE,imp,binModel,rawModel,Equations.proj] at hprev
          exact hprev
        have hh:=impChainValid _ _ _ _ _ v (andCodeValid p q v hpp hqq) hpp hrr (andLeftValid p q v hpp hqq) hpre
        simp only [mkImp,canonFE,imp,binModel,rawModel,hform,er] at hh
        simp only [at2,mkImp,canonFE,imp,binModel,rawModel,Equations.proj]
        exact hh
  exact all n (leR n) hi
#print axioms rosterProjectValid
#print axioms rosterCompileValid
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
