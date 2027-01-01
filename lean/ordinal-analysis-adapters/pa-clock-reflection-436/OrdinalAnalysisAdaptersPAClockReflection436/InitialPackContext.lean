import OrdinalAnalysisAdaptersPAClockReflection436.InitialPackLaw
import OrdinalAnalysisAdaptersPAClockReflection436.FreeOnlySourceModel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax (formHeightPR freeOnlyPR)
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open Aperture.Graded.ArrowFloor.Candidate (args3)
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k l:Nat}
attribute [local irreducible] graphTemplate mkImp directLawInstance maskedContext maskedRowFormula packGraph rosterSynthesize

theorem packGraphCross (o e:PR k)(o' e':PR l)(v:Fin k→M)(w:Fin l→M)
    (ho:eval o v=eval o' w)(he:eval e v=eval e' w)(hv:VTerm (eval e v)):
    eval (packGraph o e) v=eval (packGraph o' e') w:=by
  unfold packGraph
  apply directTemplateCross _ _ _ _ _ _ _
    (fun j=>Fin.cases (validVar _ _) (fun q=>Fin.cases (validVar _ _) (fun z=>Fin.cases hv (fun t=>t.elim0) z) q) j)
    (fun j=>Fin.cases (validVar _ _) (fun q=>Fin.cases (validVar _ _) (fun z=>Fin.cases (he ▸ hv) (fun t=>t.elim0) z) q) j) ho
  intro j
  refine Fin.cases ?_ (fun q=>Fin.cases ?_ (fun z=>Fin.cases he (fun t=>t.elim0) z) q) j
  · change eval (mkVar (.zero:PR k)) v=eval (mkVar (.zero:PR l)) w
    simp only [mkVar,canonTE,var,taggedModel,Equations.zero]
  · change eval (mkVar (constant 1:PR k)) v=eval (mkVar (constant 1:PR l)) w
    simp only [mkVar,canonTE,var,taggedModel,constE]

def packContextRow (d:PackSourceData):PR 2:=
  let i:PR 2:=.proj 0
  let p:PR 2:=.proj 1
  let o:=one first (one first p)
  let e:=one second (one first p)
  let f:=one second p
  let g:=packGraph o e
  let goal:=two (maskedRowFormula sourceFreeMask) i p
  let proof:=chooseZero (two sourceFreeMask i f)
    (weakenCode g (mkEq mkZero mkZero) (eqReflProof mkZero))
    (chooseZero i (packSideProof d false o e) (packSideProof d true o e))
  Aperture.Code.pair goal proof

theorem packContextRowValid (d:PackSourceData)(o e f i:M)
    (hd:d.Valid)(hb:d.Bounded o)(he:VTerm e)(hlo:∀j,o<ₚj→at2 PALogic.Spec.PA.NumericSyntax.varPR (Aperture.PRA.Packed.G e) j=Z)
    (ho:O≤ₚo)(hf:at1 formHeightPR f≠Z)(hfree:at1 freeOnlyPR f=O):
    let param:=pairN (pairN o e) f
    let ctx:=eval (packGraph (.proj 0) (.proj 1)) (push o (push e Fin.elim0))
    let res:=at2 (packContextRow d) i param
    Aperture.PRA.Packed.F res=Aperture.PRA.Packed.F (at2 (maskedRow sourceFreeMask) i param) ∧
    VForm (Aperture.PRA.Packed.F res) ∧ VProof (Aperture.PRA.Packed.G res) (at2 (mkImp (.proj 0) (.proj 1)) ctx (Aperture.PRA.Packed.F res)):=by
  let param:=pairN (pairN o e) f
  let v:=push i (push param Fin.elim0)
  let ip:PR 2:=.proj 0
  let pp:PR 2:=.proj 1
  let op:=one first (one first pp)
  let ep:=one second (one first pp)
  let fp:=one second pp
  have hp:eval pp v=param:=by rw [Equations.proj];rfl
  have oi:eval ip v=i:=by rw [Equations.proj];rfl
  have oo:eval op v=o:=by simp only [op,oneE,hp,param,fE,fstPair]
  have oe:eval ep v=e:=by simp only [ep,oneE,hp,param,fE,gE,fstPair,sndPair]
  have of':eval fp v=f:=by simp only [fp,oneE,hp,param,gE,sndPair]
  let g:=packGraph op ep
  let w:=push o (push e Fin.elim0)
  let g':PR 2:=packGraph (.proj 0) (.proj 1)
  let goal:=two (maskedRowFormula sourceFreeMask) ip pp
  let cp:=chooseZero (two sourceFreeMask ip fp)
    (weakenCode g (mkEq mkZero mkZero) (eqReflProof mkZero))
    (chooseZero ip (packSideProof d false op ep) (packSideProof d true op ep))
  have hctx:eval g v=eval g' w:=packGraphCross _ _ _ _ v w (by rw [oo,Equations.proj];rfl) (by rw [oe,Equations.proj];rfl) (oe.symm ▸ he)
  have hg:=packGraphValid op ep v (oe.symm ▸ he)
  have hgoal:eval goal v=at2 (maskedRowFormula sourceFreeMask) i param:=by unfold goal;rw [twoE,oi,hp]
  have hform:=maskedRowValid sourceFreeMask o e f i he
  change Aperture.PRA.Packed.F (eval (Aperture.Code.pair goal cp) v)=Aperture.PRA.Packed.F (at2 (maskedRow sourceFreeMask) i param) ∧
    VForm (Aperture.PRA.Packed.F (eval (Aperture.Code.pair goal cp) v)) ∧
    VProof (Aperture.PRA.Packed.G (eval (Aperture.Code.pair goal cp) v))
      (at2 (mkImp (.proj 0) (.proj 1)) (eval g' w) (Aperture.PRA.Packed.F (eval (Aperture.Code.pair goal cp) v)))
  rw [pairE,fstPair,sndPair,hgoal,maskedRowField]
  refine ⟨rfl,hform,?_⟩
  unfold cp
  rw [chooseE,twoE,oi,of']
  by_cases hm:at2 sourceFreeMask i f=Z
  · rw [hm,condZ,maskedRowRead,hm,condZ]
    have h:=weakenValid g (mkEq mkZero mkZero) (eqReflProof mkZero) v hg
      (validEq _ _ _ (validZero _) (validZero _)) (eqReflProofValid _ _ (validZero _))
    have eq:eval (mkEq mkZero mkZero :PR 2) v=eval (mkEq mkZero mkZero :PR 1) (push Z Fin.elim0):=by
      simp only [mkEq,canonFE,eq,binModel,rawModel,mkZero,canonTE,zero,taggedModel,Equations.zero,sndPair]
    simp only [at2,mkImp,canonFE,imp,binModel,rawModel,Equations.proj,hctx,eq] at h ⊢
    exact h
  · rw [condNZ hm,maskedRowRead,condNZ hm,chooseE,oi]
    have hlow:LowTerm op ep v:=by unfold LowTerm;rw [oo,oe];exact ⟨he,hlo⟩
    have eq:=agreementRowCross op ep ip v (oe.symm ▸ he)
    rw [oo,oe,oi] at eq
    have hproof (b:Bool)(hit:eval ip v=eval (constant (if b then 1 else 0):PR 2) v):
        VProof (eval (packSideProof d b op ep) v)
          (at2 (mkImp (.proj 0) (.proj 1)) (eval g' w) (at2 agreementRowFormula i (pairN o e))) := by
      have h:=packSideProofValid d b op ep v hd (oo.symm ▸ hb) hlow (oo.symm ▸ ho)
      have hh:=lookupIndexCongr op ip (constant (if b then 1 else 0)) ep v (oe.symm ▸ he) hit
      change VProof (eval (packSideProof d b op ep) v) (eval (mkImp g (lookupGraph op (constant (if b then 1 else 0)) ep (mkVar (constant (if b then 1 else 0))))) v) at h
      rw [←impCodeCongr v rfl hh] at h
      change VProof (eval (packSideProof d b op ep) v) (eval (mkImp g (lookupGraph op ip ep (mkVar ip))) v) at h
      have h':VProof (eval (packSideProof d b op ep) v)
        (at2 (mkImp (.proj 0) (.proj 1)) (eval g v) (eval (lookupGraph op ip ep (mkVar ip)) v)):=by
        simp only [at2,mkImp,canonFE,imp,binModel,rawModel,Equations.proj] at h ⊢
        exact h
      rw [hctx,←eq] at h';exact h'
    by_cases hz:i=Z
    · rw [hz,condZ]
      have hp:=hproof false (by rw [oi,constE,hz];rfl)
      rw [hz] at hp;exact hp
    · rw [condNZ hz]
      have hi:i=O:=by
        by_contra ho'
        exact hm (by rw [sourceFreeMaskRead];exact freeOnlySourceRead _ hf hfree _ hz ho')
      exact hproof true (by rw [oi,constE,hi];rfl)

def initialPackContextProof (d:PackSourceData)(o e n f:PR k):PR k:=
  rosterSynthesize (packContextRow d) (packGraph o e) n (maskParam o e f)

theorem initialPackContextProofValid (d:PackSourceData)(o e n f:PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))(he:LowTerm o e v)(ho:O≤ₚeval o v)
    (hf:at1 formHeightPR (eval f v)≠Z)(hfree:at1 freeOnlyPR (eval f v)=O):
    VProof (eval (initialPackContextProof d o e n f) v)
      (eval (mkImp (packGraph o e) (maskedContext sourceFreeMask o e n f)) v):=by
  let param:=pairN (pairN (eval o v) (eval e v)) (eval f v)
  let w:=push (eval o v) (push (eval e v) Fin.elim0)
  let g:=packGraph o e
  let gw:PR 2:=packGraph (.proj 0) (.proj 1)
  have hgEq:eval g v=eval gw w:=packGraphCross _ _ _ _ v w (by rw [Equations.proj];rfl) (by rw [Equations.proj];rfl) he.1
  have hg:=packGraphValid o e v he.1
  have rows (i:M):=packContextRowValid d (eval o v) (eval e v) (eval f v) i hd hb he.1 he.2 ho hf hfree
  have h:=rosterSynthesizeValid (packContextRow d) (maskedRow sourceFreeMask) (eval g v) Z (eval n v) param param hg
    (fun i _=>by rw [hgEq];exact (rows i).2) (fun i _=>(rows i).1)
  change VProof _ (at2 (mkImp (.proj 0) (.proj 1)) (eval g v) (rosterFormula Z (at2 (maskedRows sourceFreeMask) (eval n v) param) (eval n v))) at h
  rw [←maskedFormulaRead] at h
  have heq:eval (maskedContext sourceFreeMask o e n f) v=at2 (maskedFormula sourceFreeMask) (eval n v) param:=by unfold maskedContext maskParam;rw [twoE,pairE,pairE]
  unfold initialPackContextProof rosterSynthesize
  rw [oneE,twoE,pairE,twoE,maskParam,pairE,pairE]
  unfold rosterSynthesize at h
  rw [at3,oneE,twoE,Equations.proj,pairE,Equations.proj,twoE,Equations.proj,Equations.proj,gE] at h
  simp only [at2,mkImp,canonFE,imp,binModel,rawModel,Equations.proj,heq] at h ⊢
  exact h
#print axioms initialPackContextProofValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
