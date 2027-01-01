import OrdinalAnalysisAdaptersPAClockReflection436.MaskedAgreement
import OrdinalAnalysisAdaptersPAModel436.RosterSynthesis
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local irreducible] maskedProjection maskedRowFormula maskedContext rosterSynthesize

def transportParam (o e n a b:PR k):PR k:=
  Aperture.Code.pair (Aperture.Code.pair o e) (Aperture.Code.pair n (Aperture.Code.pair a b))
def transportRow (src dst:PR 2):PR 2:=
  let i:PR 2:=.proj 0
  let p:PR 2:=.proj 1
  let o:PR 2:=one first (one first p)
  let e:PR 2:=one second (one first p)
  let n:PR 2:=one first (one second p)
  let a:PR 2:=one first (one second (one second p))
  let b:PR 2:=one second (one second (one second p))
  let ctx:PR 2:=maskedContext src o e n a
  let goal:PR 2:=two (maskedRowFormula dst) i (maskParam o e b)
  let proof:PR 2:=chooseZero (two dst i b)
    (weakenCode ctx (mkEq mkZero mkZero) (eqReflProof mkZero)) (maskedProjection src o e n a i)
  Aperture.Code.pair goal proof

theorem transportRowValid (src dst:PR 2)(o e n a b i:M)(he:VTerm e)(hi:i<ₚn)
    (h:at2 dst i b≠Z→at2 src i a≠Z):
    let param:=pairN (pairN o e) (pairN n (pairN a b))
    let ctx:=at2 (maskedFormula src) n (pairN (pairN o e) a)
    let result:=at2 (transportRow src dst) i param
    F result=F (at2 (maskedRow dst) i (pairN (pairN o e) b)) ∧
    VForm (F result) ∧ VProof (G result) (at2 (mkImp (.proj 0) (.proj 1)) ctx (F result)) := by
  let param:=pairN (pairN o e) (pairN n (pairN a b))
  let v:=push i (push param Fin.elim0)
  let ip:PR 2:=.proj 0
  let pp:PR 2:=.proj 1
  let op:=one first (one first pp)
  let ep:=one second (one first pp)
  let np:=one first (one second pp)
  let ap:=one first (one second (one second pp))
  let bp:=one second (one second (one second pp))
  have hpp:eval pp v=param:=by rw [Equations.proj];rfl
  have ho:eval op v=o:=by simp only [op,oneE,hpp,param,fE,fstPair]
  have heq:eval ep v=e:=by simp only [ep,oneE,hpp,param,fE,gE,fstPair,sndPair]
  have hn:eval np v=n:=by simp only [np,oneE,hpp,param,fE,gE,fstPair,sndPair]
  have ha:eval ap v=a:=by simp only [ap,oneE,hpp,param,fE,gE,fstPair,sndPair]
  have hb:eval bp v=b:=by simp only [bp,oneE,hpp,param,fE,gE,fstPair,sndPair]
  have hx:eval ip v=i:=by rw [Equations.proj];rfl
  let ctx:PR 2:=maskedContext src op ep np ap
  let goal:PR 2:=two (maskedRowFormula dst) ip (maskParam op ep bp)
  let cp:=chooseZero (two dst ip bp)
    (weakenCode ctx (mkEq mkZero mkZero) (eqReflProof mkZero)) (maskedProjection src op ep np ap ip)
  have hctx:eval ctx v=at2 (maskedFormula src) n (pairN (pairN o e) a):=by
    unfold ctx maskedContext maskParam;rw [twoE,pairE,pairE,ho,heq,hn,ha]
  have hgoal:eval goal v=at2 (maskedRowFormula dst) i (pairN (pairN o e) b):=by
    unfold goal maskParam;rw [twoE,pairE,pairE,hx,ho,heq,hb]
  have hg:=maskedContextValid src op ep np ap v (heq.symm ▸ he)
  have hform:=maskedRowValid dst o e b i he
  change F (eval (Aperture.Code.pair goal cp) v)=F (at2 (maskedRow dst) i (pairN (pairN o e) b)) ∧
    VForm (F (eval (Aperture.Code.pair goal cp) v)) ∧
    VProof (G (eval (Aperture.Code.pair goal cp) v)) (at2 (mkImp (.proj 0) (.proj 1)) (at2 (maskedFormula src) n (pairN (pairN o e) a)) (F (eval (Aperture.Code.pair goal cp) v)))
  rw [pairE,fstPair,sndPair,hgoal,maskedRowField]
  refine ⟨rfl,hform,?_⟩
  unfold cp
  rw [chooseE,twoE,hx,hb]
  by_cases hm:at2 dst i b=Z
  · rw [hm,condZ,maskedRowRead,hm,condZ]
    have hp:=weakenValid ctx (mkEq mkZero mkZero) (eqReflProof mkZero) v hg
      (validEq _ _ _ (validZero _) (validZero _)) (eqReflProofValid _ _ (validZero _))
    have eq:eval (mkEq mkZero mkZero :PR 2) v=eval (mkEq mkZero mkZero :PR 1) (push Z Fin.elim0):=by
      simp only [mkEq,canonFE,eq,binModel,rawModel,mkZero,canonTE,zero,taggedModel,Equations.zero,sndPair]
    simp only [at2,mkImp,canonFE,imp,binModel,rawModel,Equations.proj,hctx,eq] at hp ⊢
    exact hp
  · rw [condNZ hm,maskedRowRead,condNZ hm]
    have hp:=maskedProjectionValid src op ep np ap ip v (heq.symm ▸ he) (by rw [hx,hn];exact hi) (by rw [hx,ha];exact h hm)
    have eq:=agreementRowCross op ep ip v (heq.symm ▸ he)
    rw [ho,heq,hx] at eq
    have ec:eval (maskedContext src op ep np ap) v=at2 (maskedFormula src) n (pairN (pairN o e) a):=hctx
    simp only [at2,mkImp,canonFE,imp,binModel,rawModel,Equations.proj,ec,←eq] at hp ⊢
    exact hp

def maskTransportProof (src dst:PR 2)(o e n a b:PR k):PR k:=
  rosterSynthesize (transportRow src dst) (maskedContext src o e n a) n (transportParam o e n a b)

theorem maskTransportProofValid (src dst:PR 2)(o e n a b:PR k)(v:Fin k→M)
    (he:VTerm (eval e v))
    (h:∀i,i<ₚeval n v→at2 dst i (eval b v)≠Z→at2 src i (eval a v)≠Z):
    VProof (eval (maskTransportProof src dst o e n a b) v)
      (eval (mkImp (maskedContext src o e n a) (maskedContext dst o e n b)) v) := by
  let srcCtx:=at2 (maskedFormula src) (eval n v) (pairN (pairN (eval o v) (eval e v)) (eval a v))
  let dstParam:=pairN (pairN (eval o v) (eval e v)) (eval b v)
  let param:=pairN (pairN (eval o v) (eval e v)) (pairN (eval n v) (pairN (eval a v) (eval b v)))
  have hsrc:eval (maskedContext src o e n a) v=srcCtx:=by unfold maskedContext maskParam;rw [twoE,pairE,pairE]
  have good:=rosterSynthesizeValid (transportRow src dst) (maskedRow dst) srcCtx Z (eval n v) param dstParam
    (hsrc ▸ maskedContextValid src o e n a v he)
    (fun i hi=>(transportRowValid src dst (eval o v) (eval e v) (eval n v) (eval a v) (eval b v) i he hi (h i hi)).2)
    (fun i hi=>(transportRowValid src dst (eval o v) (eval e v) (eval n v) (eval a v) (eval b v) i he hi (h i hi)).1)
  change VProof _ (at2 (mkImp (.proj 0) (.proj 1)) srcCtx (rosterFormula Z (at2 (maskedRows dst) (eval n v) dstParam) (eval n v))) at good
  rw [←maskedFormulaRead] at good
  have hdst:eval (maskedContext dst o e n b) v=at2 (maskedFormula dst) (eval n v) dstParam:=by unfold maskedContext maskParam;rw [twoE,pairE,pairE]
  unfold maskTransportProof rosterSynthesize
  rw [oneE,twoE,pairE,twoE,hsrc,transportParam,pairE,pairE,pairE,pairE]
  unfold rosterSynthesize at good
  rw [at3,oneE,twoE,Equations.proj,pairE,Equations.proj,twoE,Equations.proj,Equations.proj,gE] at good
  simp only [at2,mkImp,canonFE,imp,binModel,rawModel,Equations.proj,hdst,hsrc] at good ⊢
  exact good
#print axioms maskTransportProofValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
